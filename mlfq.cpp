// Autor: Sebastian Izquierdo Saavedra
// Simulador MLFQ 

#include <iostream>
#include <fstream>
#include <vector>
#include <deque>
#include <string>
#include <algorithm>
#include <iomanip>
#include <numeric>  
using namespace std;

// Quita espacios en blanco al inicio y al final
static string trim(const string &s) {
    size_t a=0, b=s.size();
    while(a<b && isspace(static_cast<unsigned char>(s[a]))) ++a;
    while(b>a && isspace(static_cast<unsigned char>(s[b-1]))) --b;
    return s.substr(a, b-a);
}

// Divide un string en partes usando un delimitador
static vector<string> split(const string &s, char delim=';') {
    vector<string> out;
    string cur;
    for(char c: s) {
        if(c==delim) { out.push_back(cur); cur.clear(); }
        else cur.push_back(c);
    }
    out.push_back(cur);
    for(auto &t: out) t = trim(t);
    return out;
}

// ---------------- Clase Process ----------------
class Process {
private:
    string id;
    int BT, AT, Q, Pr;
    int remaining;
    int start_time, completion_time;
public:
    Process(string id_, int bt, int at, int q, int pr) {
        id = id_; BT = bt; AT = at; Q = q; Pr = pr;
        remaining = bt;
        start_time = -1; completion_time = -1;
    }
    string getId(){ return id; }
    int getBT(){ return BT; }
    int getAT(){ return AT; }
    int getQ(){ return Q; }
    int getPr(){ return Pr; }
    int getRemaining(){ return remaining; }
    void setRemaining(int r){ remaining = r; }
    int getStart(){ return start_time; }
    void setStart(int t){ start_time = t; }
    int getCT(){ return completion_time; }
    void setCT(int t){ completion_time = t; }
};

// ---------------- Clase base Scheduler ----------------
class Scheduler {
public:
    virtual int choose(deque<int> &ready, vector<Process*> &procs) = 0;
    virtual ~Scheduler(){}
};

// ---------------- Round Robin ----------------
class RR : public Scheduler {
private:
    int quantum;
    vector<int> quantum_left; 
public:
    RR(int q, int n): quantum(q), quantum_left(n,0) {}
    int choose(deque<int> &ready, vector<Process*> &procs) {
        return ready.front(); 
    }
    int getQuantum(){ return quantum; }
    int& qLeft(int pid){ return quantum_left[pid]; }
};

// ---------------- Shortest Job First ----------------
class SJF : public Scheduler {
public:
    int choose(deque<int> &ready, vector<Process*> &procs){
        int best = ready.front();
        for(int pid: ready){
            if(procs[pid]->getRemaining() < procs[best]->getRemaining())
                best = pid;
        }
        return best;
    }
};

// ---------------- Shortest Time to Completion First ----------------
class STCF : public Scheduler {
public:
    int choose(deque<int> &ready, vector<Process*> &procs){
        int best = ready.front();
        for(int pid: ready){
            if(procs[pid]->getRemaining() < procs[best]->getRemaining())
                best = pid;
        }
        return best;
    }
};

// ---------------- Clase MLFQ ----------------
class MLFQ {
private:
    vector<Process*> &procs;
    vector<deque<int>> ready;     
    vector<Scheduler*> schedulers; 
    vector<int> curQueue;
    int numQueues;
    int time, completed, nextArrivalIdx;
    vector<int> order;
public:
    MLFQ(vector<Process*> &p, vector<pair<string,int>> policies): procs(p) {
        numQueues = policies.size();
        ready.resize(numQueues+1);
        curQueue.resize(p.size());
        for(int i=0;i<p.size();i++) curQueue[i]=p[i]->getQ();

        for(auto pol: policies){
            if(pol.first=="RR") schedulers.push_back(new RR(pol.second,p.size()));
            else if(pol.first=="SJF") schedulers.push_back(new SJF());
            else if(pol.first=="STCF") schedulers.push_back(new STCF());
        }

        order.resize(p.size());
        iota(order.begin(), order.end(), 0);
        sort(order.begin(), order.end(), [&](int a,int b){
            if(procs[a]->getAT()!=procs[b]->getAT())
                return procs[a]->getAT()<procs[b]->getAT();
            return procs[a]->getId()<procs[b]->getId();
        });
        time=0; completed=0; nextArrivalIdx=0;
    }

    void admit_arrivals(){
        while(nextArrivalIdx<procs.size() && procs[order[nextArrivalIdx]]->getAT()<=time){
            int pid=order[nextArrivalIdx];
            ready[curQueue[pid]].push_back(pid);
            nextArrivalIdx++;
        }
    }

    int highest_nonempty(){
        int q_found = -1;
        for(int q=1;q<=numQueues;q++) {
            if(!ready[q].empty() && q_found==-1) {
                q_found = q;
            }
        }
        return q_found;
    }

    void run(){
        admit_arrivals();
        while(completed<procs.size()){
            int activeQ=highest_nonempty();
            if(activeQ==-1){
                if(nextArrivalIdx<procs.size()){
                    int nextAT = procs[order[nextArrivalIdx]]->getAT();
                    if(time<nextAT) time=nextAT;
                    admit_arrivals();
                }
            } else {
                Scheduler* sched=schedulers[activeQ-1];
                int chosen=sched->choose(ready[activeQ],procs);
                if(procs[chosen]->getStart()==-1) procs[chosen]->setStart(time);

                if(RR* rr=dynamic_cast<RR*>(sched)){
                    if(rr->qLeft(chosen)==0) rr->qLeft(chosen)=rr->getQuantum();
                    procs[chosen]->setRemaining(procs[chosen]->getRemaining()-1);
                    time++; admit_arrivals();
                    if(procs[chosen]->getRemaining()<=0){
                        procs[chosen]->setCT(time);
                        ready[activeQ].pop_front();
                        rr->qLeft(chosen)=0; completed++;
                    } else {
                        rr->qLeft(chosen)--;
                        if(rr->qLeft(chosen)<=0){
                            ready[activeQ].pop_front();
                            ready[activeQ].push_back(chosen);
                            rr->qLeft(chosen)=0;
                        }
                    }
                }
                else if(dynamic_cast<SJF*>(sched)){
                    auto &dq=ready[activeQ];
                    dq.erase(find(dq.begin(),dq.end(),chosen));
                    while(procs[chosen]->getRemaining()>0){
                        procs[chosen]->setRemaining(procs[chosen]->getRemaining()-1);
                        time++; admit_arrivals();
                    }
                    procs[chosen]->setCT(time); completed++;
                }
                else if(dynamic_cast<STCF*>(sched)){
                    procs[chosen]->setRemaining(procs[chosen]->getRemaining()-1);
                    time++; admit_arrivals();
                    if(procs[chosen]->getRemaining()<=0){
                        procs[chosen]->setCT(time);
                        auto &dq=ready[activeQ];
                        dq.erase(find(dq.begin(),dq.end(),chosen));
                        completed++;
                    }
                }
            }
        }
    }
};

int main(int argc, char** argv){
    if(argc<3){ cerr<<"Uso: "<<argv[0]<<" entrada.txt salida.txt [esquema]\n"; return 1; }
    string inname=argv[1], outname=argv[2];
    int scheme=(argc>=4)?atoi(argv[3]):1; if(scheme<1||scheme>3) scheme=1;

    vector<pair<string,int>> policies;
    if(scheme==1) policies={{"RR",3},{"RR",5},{"RR",4},{"SJF",0}};
    else if(scheme==2) policies={{"RR",2},{"RR",3},{"RR",4},{"STCF",0}};
    else policies={{"RR",3},{"RR",5},{"RR",6},{"RR",20}};

    vector<Process*> procs;
    ifstream fin(inname);
    string line;
    while(getline(fin,line)){
        if(line.empty()||line[0]=='#') {
            // nada
        } else {
            auto parts=split(line,';');
            procs.push_back(new Process(parts[0],stoi(parts[1]),stoi(parts[2]),stoi(parts[3]),stoi(parts[4])));
        }
    }

    MLFQ sim(procs,policies);
    sim.run();

    ofstream fout(outname);
    fout<<"# etiqueta; BT; AT; Q; Pr; WT; CT; RT; TAT\n";
    double sumWT=0,sumRT=0,sumTAT=0; int n=procs.size();
    for(auto p:procs){
        int CT=p->getCT();
        int RT=p->getStart()-p->getAT();
        int TAT=CT-p->getAT();
        int WT=TAT-p->getBT();
        fout<<p->getId()<<";"<<p->getBT()<<";"<<p->getAT()<<";"<<p->getQ()<<";"<<p->getPr()
            <<";"<<WT<<";"<<CT<<";"<<RT<<";"<<TAT<<"\n";
        sumWT+=WT; sumRT+=RT; sumTAT+=TAT;
    }

    fout<<fixed<<setprecision(1);
    fout<<"WT="<<(sumWT/n)<<"; CT="<<(sumTAT/n)
        <<"; RT="<<(sumRT/n)<<"; TAT="<<(sumTAT/n)<<";\n";

    cout<<"Simulacion terminada. Salida en: "<<outname<<"\n";
    return 0;
}

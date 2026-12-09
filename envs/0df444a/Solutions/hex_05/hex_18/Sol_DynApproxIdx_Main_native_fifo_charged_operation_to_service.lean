-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_charged_operation_to_service
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:53:44.568142+00:00
-- url     : https://prove2.me/submissions/e5e408ef-5648-4d0e-bda7-c0160a7e659f

import Theorems.hex_c5.hex_6b.Thm_DynApproxIdx_Main_native_fifo_half_phase_progress
import Definitions.hex_a5.hex_ed.Def_DynApproxIdx_Main_NativeOperationServiceBoundary
import Theorems.hex_4e.hex_7a.Thm_DynApproxIdx_Main_native_fifo_completed_live_interval
import Theorems.hex_ca.hex_0e.Thm_DynApproxIdx_Main_native_fifo_stages_arrival
import Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary
import Theorems.hex_45.hex_12.Thm_DynApproxIdx_Main_canonical_replay_scripts
import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
import Theorems.hex_ff.hex_4d.Thm_DynApproxIdx_Main_materialize_phase_edit_log
import Theorems.hex_2e.hex_c5.Thm_DynApproxIdx_Main_native_fifo_host_input_timeline
import Theorems.hex_79.hex_3f.Thm_DynApproxIdx_Main_native_fifo_advances_snapshot_history
import Theorems.hex_59.hex_e8.Thm_DynApproxIdx_Main_native_fifo_advances_initializer_history
import Theorems.hex_fe.hex_d3.Thm_DynApproxIdx_Main_native_fifo_round_credit
import Theorems.hex_8b.hex_ba.Thm_DynApproxIdx_Main_native_fifo_materialized_snapshot_at_rotation
import Theorems.hex_aa.hex_56.Thm_DynApproxIdx_Main_native_fifo_service_batch
import Theorems.hex_90.hex_20.Thm_DynBrooks_bank_streaming_source_job
import Theorems.hex_e2.hex_bf.Thm_DynBrooks_banked_source_coroutine
import Theorems.hex_c2.hex_e2.Thm_DynBrooks_banked_source_instruction_step
import Theorems.hex_2f.hex_f8.Thm_DynBrooks_banked_source_data_correct
import Definitions.hex_89.hex_c6.Def_DynApproxIdx_Main_NativeOperationCharges
import Theorems.hex_c6.hex_6e.Thm_DynApproxIdx_Main_native_fifo_seven_bank_accounting
import Theorems.hex_67.hex_0b.Thm_DynApproxIdx_Main_native_fifo_boundary_bank_budgets
import Theorems.hex_62.hex_fb.Thm_DynApproxIdx_Main_native_fifo_linear_snapshot_footprint

namespace NativeChargeProof
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option maxHeartbeats 1500000
theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl


private theorem blockedStep {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:BankCompleted L c) :bankStep L ω c=c := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=h;simp [bankStep,step,cmd,inp,List.getElem?_map,BankInstr.coreOpcode]
private theorem bankFixed {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:bankStep L ω c=c) (n : ℕ) : bankRun L ω c n=c := by
  induction n with
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h
theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private theorem hostUntil {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (ops : List (List ℕ)) (last i : ℕ)
    (c : BankConfig w) (n : ℕ) (early : ∀ a<n,¬BankCompleted L (bankRun L ω c a)) :
    (hostTick L ops last ω)^[n] (⟨i,c⟩:HostCursor w)=⟨i,bankRun L ω c n⟩ := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih (fun a ha=>early _ (by omega))]
    have openNow:=early n (by omega)
    simp only [hostTick,openNow,if_false]
    change (⟨i,bankStep L ω (bankRun L ω c n)⟩:HostCursor w)=⟨i,_⟩
    rw [show bankRun L ω c (n+1)=bankStep L ω (bankRun L ω c n) from Function.iterate_succ_apply' _ _ _]

private theorem snapshotWrites {w} (f:(ℕ×ℕ)→₀BitVec w) (xs:List (ℕ×ℕ)) (b:Fin 3) (base r:ℕ) :
    (xs.foldl (fun (g:(ℕ×ℕ)→₀BitVec w) (z:ℕ×ℕ)=>g.update (snapshotBank,base+z.2) (BitVec.ofNat w z.1)) f) (b.val,r)=f (b.val,r) :=by
  induction xs generalizing f with
  | nil=>rfl
  | cons z zs ih=>
    rw [List.foldl_cons,ih,Finsupp.update_apply,if_neg];intro eq
    have := congrArg Prod.fst eq;change b.val=3 at this;omega
private theorem fifoFrame {w} (f:(ℕ×ℕ)→₀BitVec w) (b:Fin 3) (tail r:ℕ) (v:QueueSlot w) :
    queueWrite f queueBank tail v (b.val,r)=f (b.val,r) :=by
  simp [queueWrite,Finsupp.update_apply,queueBank,show b.val≠4 by omega,show b.val≠5 by omega,show b.val≠6 by omega]

private theorem selectMem {w : ℕ} (d : BankConfig w) (b i : ℕ) : i∈bankKeys d b ↔ d.cells (b,i) ≠ 0 := by
  constructor
  · intro hm
    obtain ⟨⟨j,a⟩,hmem,hkey⟩:=Finset.mem_image.mp hm
    obtain ⟨hcell,hb⟩:=Finset.mem_filter.mp hmem
    change j=b at hb
    change a=i at hkey
    subst j; subst a
    exact Finsupp.mem_support_iff.mp hcell
  · intro hm
    exact Finset.mem_image.mpr ⟨(b,i),Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hm,rfl⟩,rfl⟩

private theorem currentSpace {w : ℕ} (b : ℕ) (c d : BankConfig w) (s : Config w)
    (hc : ∀ i,d.cells (b,i)=s.mem i) (other : ∀ k ≠ b, ∀ i,d.cells (k,i)=c.cells (k,i)) :
    (d.cells.support.card : ℕ∞) = (otherBankCells c b : ℕ∞)+usedCells s := by
  have aux : ∀ (k : ℕ×ℕ), k.1 ≠ b → d.cells k=c.cells k := fun k h => other k.1 h k.2
  have same : d.cells.support.filter (fun k => k.1 ≠ b)=c.cells.support.filter (fun k => k.1 ≠ b) := by
    ext k
    by_cases h : k.1=b
    · simp [h]
    · simp [h,Finsupp.mem_support_iff,aux k h]
  have inj : Set.InjOn (Prod.snd : ℕ×ℕ → ℕ) (↑(d.cells.support.filter (fun k => k.1=b)) : Set (ℕ×ℕ)) := by
    intro x hx y hy he
    apply Prod.ext _ he
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have setEq : {i : ℕ | s.mem i ≠ 0}=(bankKeys d b : Set ℕ) := by
    ext i; simp only [Set.mem_ofPred_eq,Finset.mem_coe,selectMem,hc]
  have total:=Finset.card_filter_add_card_filter_not (s:=d.cells.support) (fun k => k.1=b)
  unfold otherBankCells usedCells
  rw [setEq,Set.encard_coe_eq_coe_finsetCard,bankKeys,Finset.card_image_of_injOn inj,←Nat.cast_add,←same]
  exact congrArg (fun z : ℕ => (z:ℕ∞)) (total.symm.trans (Nat.add_comm _ _))


private theorem key {w b i : ℕ} (u : BankConfig w) : i∈bankKeys u b ↔ u.cells (b,i)≠0:=by
  unfold bankKeys;simp [Finset.mem_image,Prod.exists,Finsupp.mem_support_iff]
private theorem occupancy {w : ℕ} (u : BankConfig w) (b : ℕ) (x : Config w) (data : ∀ i,u.cells (b,i)=x.mem i) :
    usedCells x=((bankKeys u b).card:ℕ∞):=by
  let keys:=bankKeys u b
  have same:{i:ℕ | x.mem i≠0}=(keys:Set ℕ):=by
    ext i;change (x.mem i≠0) ↔ i∈bankKeys u b;rw [key,data]
  unfold usedCells;rw [same,Set.encard_coe_eq_coe_finsetCard]
private def parsedHeader (o : Op) : List ℕ:=match o with | .qry l pat=>[2+l.code,pat.length] | _=>o.words
private def rawInput (o : Op) : List ℕ:=match o with | .qry _ pat=>pat | _=>[]
private def isEdit (o : Op) : Bool:=match o with | .qry _ _=>false | _=>true
private noncomputable def snapshotWrite {w} (f:(ℕ×ℕ)→₀BitVec w) (o : Op) (n base count : ℕ) :=
  let plan:=TextScan.ofOp n o;let ws:=if isEdit o then plan.length::TextScan.words plan else []
  ws.zipIdx.foldl (fun (g : (ℕ×ℕ)→₀BitVec w) z=>g.update (snapshotBank,base+7*count+z.2) (BitVec.ofNat w z.1)) f
private noncomputable def staged {w} (f:(ℕ×ℕ)→₀BitVec w) (o : Op) (n base count tail : ℕ) :=
  let g:=snapshotWrite f o n base count
  match o with
  | .ins i x=>queueWrite g queueBank tail ⟨0,BitVec.ofNat w i,BitVec.ofNat w x⟩
  | .del i=>queueWrite g queueBank tail ⟨1,BitVec.ofNat w i,0⟩
  | .qry _ _=>g
private theorem stagedSource {w} (f:(ℕ×ℕ)→₀BitVec w) (o:Op) (n b cnt tail:ℕ) (bank:Fin 3) (a:ℕ) :
    staged f o n b cnt tail (bank.val,a)=f (bank.val,a):=by
  cases o <;>simp only [staged,fifoFrame,snapshotWrite,snapshotWrites]
private theorem fromRead {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (s : BankConfig w) (a : ℕ)
    (openNow:¬BankCompleted L (bankRun L ω s a)) (h:∃ t,BankCompleted L (bankRun L ω s t)) :
    ∃ b,BankCompleted L (bankRun L ω (bankRun L ω s a) b):=by
  obtain ⟨t,done⟩:=h;have later:a ≤ t:=by by_contra ng;exact noEarly L ω s a openNow t (by omega) done
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le later
  exact ⟨b,(runAdd L ω s a b) ▸ done⟩
private theorem ingressLive (linked : LinkedProgramSpec) (scan : OracleScanSpec) (core : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) (ingress : ReplayIngressSpec)
    (R : Program) (cap slice k : ℕ) (σ : List Op) (last op : ℕ) (o : Op) (b : Fin 3) {w} (ω v:ℕ→BitVec w)
    (c : BankConfig w) (x : Config w) (n base count tail : ℕ) :
    let L:=program R cap slice;let loc:=address R cap slice;let A:=liveScript k σ op;let η:=laneWords A.tag v
    let init:=initialCursor w k;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) init v r).seen
    let reach:=fun (d:BankConfig w)=>∃r,(hostTick L (σ.map Op.words) last ω)^[r] init=⟨op,d⟩
    DemandMatches (demand R cap slice k σ last w) ω v → reach c → LaneBank R b seen A.tag c x →
    ((∃y,complete R η (feed x o.words)=some y) ∨ ∃j,BankCompleted L (bankRun L ω c j)) →
    c.cpu.pc=loc .waitInput → c.cpu.input=o.words → c.cpu.mem 3=BitVec.ofNat w n →
    c.cpu.mem Reg.live=BitVec.ofNat w b.val → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
    c.cpu.mem Reg.two=BitVec.ofNat w 2 → c.cpu.mem Reg.three=BitVec.ofNat w 3 → c.cpu.mem Reg.seven=BitVec.ofNat w 7 →
    c.cpu.mem Reg.openLog=BitVec.ofNat w base → c.cpu.mem Reg.openCount=BitVec.ofNat w count →
    c.cpu.mem Reg.tail=BitVec.ofNat w tail → c.cpu.mem (Reg.queueBase+2)=1 →
    base+7*count+7 < 2^w → tail+1 < 2^w → 6 < 2^(w-1) → (rawInput o).length+1 < 2^(w-1) →
    (∀j a,o=.ins j a → j ≤ n) → (∀j,o=.del j → j<n) →
    ∃ t y,let d:=bankRun L ω c t
      d.cpu.pc=loc .liveDone ∧ d.cpu.input=[] ∧ reach d ∧ complete R η (feed x o.words)=some y ∧
      IsCompleted R y ∧ LaneBank R b seen A.tag d y ∧ d.cpu.output=c.cpu.output++y.output.drop x.output.length ∧
      (∀ j≠A.tag,seen d.cpu.coinPos j=seen c.cpu.coinPos j) ∧ (∀ j ≤ t,¬BankCompleted L (bankRun L ω c j)) ∧
      d.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength n o) ∧ d.cpu.mem Reg.openCount=BitVec.ofNat w (count+(isEdit o).toNat) ∧
      d.cpu.mem Reg.tail=BitVec.ofNat w (tail+(isEdit o).toNat) ∧ (∀ j≠b.val,∀ a,d.cells (j,a)=staged c.cells o n base count tail (j,a)) ∧
      (∀ r,2 ≤ r → (r<16 ∨ 22 ≤ r) → r∉([3,24,25,65,68,69,70,96]:List ℕ) →
        (r<sourceMarks R b ∨ sourceMarks R b+R.length ≤ r) → d.cpu.mem r=c.cpu.mem r) ∧
      ∃ N : ℕ,y=run R η (feed x o.words) N ∧ (N:ℕ∞)=time R η (feed x o.words) ∧ t≤54+(N+1)*(R.length+25) ∧
        ∀j≤t,∃ i≤N,((bankRun L ω c j).cells.support.card:ℕ∞)≤(otherBankCells c b.val:ℕ∞)+usedCells (run R η (feed x o.words) i)+15 :=by
  intro L loc A η init seen reach paired reachable source fin pc input length role one zero two three seven log countAt tailAt queueOne fit tailFit wide rawFit ins del
  let st:=feed x o.words;let raw:=rawInput o
  have link:∀l j,j<(block R cap slice loc l).length → L[loc l+j]?=(block R cap slice loc l)[j]?:=(linked R cap slice).2
  obtain ⟨a,ma,parsed,ln,fr,io,_⟩:=ingress.1 L (loc .waitInput) (loc .edit) (loc .query) (link .waitInput) w ω c n o pc input length one zero wide del
  let u:=bankRun L ω c a
  have frame (r:ℕ) (h:r≠3) (hr:r<16 ∨ 19<r):u.cpu.mem r=c.cpu.mem r:=fr r h hr
  obtain ⟨c1,out1,pos1⟩:=io a le_rfl
  have raw1:u.cpu.input=raw:=by cases o <;> exact parsed.2.1
  obtain ⟨btime,mb,runPC,cb,ib,ob,pb,words,counts,tails,fr2,open2,peak2⟩:=
    native_fifo_stages_arrival linked R cap slice w ω u o n base count tail parsed ln
      ((frame _ (by decide) (by decide)).trans one) ((frame _ (by decide) (by decide)).trans zero)
      ((frame _ (by decide) (by decide)).trans two) ((frame _ (by decide) (by decide)).trans three)
      ((frame _ (by decide) (by decide)).trans seven) ((frame _ (by decide) (by decide)).trans log)
      ((frame _ (by decide) (by decide)).trans countAt) ((frame _ (by decide) (by decide)).trans tailAt)
      ((frame _ (by decide) (by decide)).trans queueOne) (by omega) fit tailFit ins del
  let z:=bankRun L ω u btime
  have effect:z.cells=staged c.cells o n base count tail:=by
    change z.cells=staged u.cells o n base count tail at cb;change u.cells=c.cells at c1;rwa [c1] at cb
  have combined:bankRun L ω c (a+btime)=z:=runAdd L ω c a btime
  have zopen:¬BankCompleted L z:=open2 _ le_rfl
  have rz:reach z:=by
    obtain ⟨r,r0⟩:=reachable;refine ⟨a+btime+r,?_⟩
    rw [Function.iterate_add_apply,r0,hostUntil L ω (σ.map Op.words) last op c (a+btime) (fun j hj=>noEarly L ω c _ (combined▸zopen) j hj.le),combined]
  obtain ⟨marks,data,cnt⟩:=source
  have bankZ:∀ i,z.cells (b.val,i)=st.mem i:=by intro i;rw [effect,stagedSource];exact data i
  have high:128 ≤ sourceMarks R b:=by simp [sourceMarks]
  have zmarks:SourcePCMarks z (sourceMarks R b) R.length st.pc:=by
    intro i hi;exact (fr2 _ (by simp [Reg.tmp,Reg.ptr,Reg.rawLeft,Reg.headerLeft,Reg.openCount,Reg.tail,Reg.queueBase];omega)).trans ((frame _ (by omega) (by omega)).trans (marks i hi))
  have pz:z.cpu.coinPos=c.cpu.coinPos:=pb.trans pos1
  have here:((∃ y,complete R η st=some y) ∨ ∃j,BankCompleted L (bankRun L ω z j)):=fin.imp id (fun fut=>by rw [←combined];exact fromRead L ω c _ (combined▸zopen) fut)
  obtain ⟨l,y,lp,lemp,virtual,closed,wrote,ym,yb,otherBank,otherReg,yc,others,unblocked,_,reachedY,N,stateY,exactTime,lbound,memory⟩:=
    native_fifo_completed_live_interval linked scan core jobs R cap slice k σ last op b ω v paired z st _ rz wide runPC
    (by change z.cpu.input=u.cpu.input at ib;rw [ib,raw1];exact rawFit)
    ((fr2 _ (by decide)).trans ((frame _ (by decide) (by decide)).trans role))
    ((fr2 _ (by decide)).trans ((frame _ (by decide) (by decide)).trans one))
    ((fr2 _ (by decide)).trans ((frame _ (by decide) (by decide)).trans zero))
    zmarks (words x) bankZ (pz ▸ cnt) here
  let d:=bankRun L ω z l
  have whole:bankRun L ω c (a+btime+l)=d:=by rw [runAdd,combined]
  have low (r : ℕ) (lo:2 ≤ r) (range:r<16 ∨ 22 ≤ r) (n24:r≠24) (bound:r<128) : d.cpu.mem r=z.cpu.mem r :=
    otherReg r lo range n24 (Or.inl (by omega))
  refine ⟨a+btime+l,y,?_⟩;dsimp only;rw [whole]
  refine ⟨lp,lemp,reachedY,virtual,closed,⟨ym,yb,yc⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have output:z.cpu.output=c.cpu.output:=ob.trans out1;change d.cpu.output=z.cpu.output++_ at wrote;rw [wrote,output];rfl
  · intro j ne;exact (others j ne).trans (congrArg (fun r=>seen r j) pz)
  · exact noEarly L ω c _ (whole ▸ unblocked l le_rfl)
  · exact (low 3 (by decide) (by decide) (by decide) (by decide)).trans ((fr2 _ (by decide)).trans ln)
  · exact (low Reg.openCount (by decide) (by decide) (by decide) (by decide)).trans counts
  · exact (low Reg.tail (by decide) (by decide) (by decide) (by decide)).trans tails
  · intro j ne r;rw [otherBank j ne,effect]
  · intro r lo normal skip area
    have unchanged:=otherReg r lo normal (by simp at skip;omega) area
    exact unchanged.trans ((fr2 r (by simp at skip; simp [Reg.tmp,Reg.ptr,Reg.rawLeft,Reg.headerLeft,Reg.openCount,Reg.tail,Reg.queueBase];omega)).trans
      (frame r (by simp at skip;omega) (by omega)))

  · let M:=(bankKeys c b.val).card
    have mem0:usedCells st=(M:ℕ∞):=occupancy c b.val st data
    have c0:=currentSpace b.val c c st data (fun _ _ _=>rfl)
    have z0:=currentSpace b.val z z st bankZ (fun _ _ _=>rfl)
    rw [mem0,←Nat.cast_add] at c0 z0
    have orig:c.cells.support.card=otherBankCells c b.val+M:=by exact_mod_cast c0
    have zcount:z.cells.support.card=otherBankCells z b.val+M:=by exact_mod_cast z0
    have headBound:=peak2 btime le_rfl
    change z.cells.support.card≤u.cells.support.card+10 at headBound
    change u.cells=c.cells at c1;rw [c1] at headBound
    have other:otherBankCells z b.val≤otherBankCells c b.val+10:=by omega
    refine ⟨N,stateY,exactTime,by omega,?_⟩
    intro j hj
    by_cases earlier:j≤a+btime
    · have h:(bankRun L ω c j).cells.support.card≤c.cells.support.card+10:=by
        by_cases small:j≤a
        · rw [(io j small).1];omega
        · rw [show j=a+(j-a) by omega,runAdd]
          have m:=peak2 (j-a) (by omega);change _≤u.cells.support.card+10 at m;rwa [c1] at m
      refine ⟨0,Nat.zero_le _,?_⟩
      change ((bankRun L ω c j).cells.support.card:ℕ∞)≤(otherBankCells c b.val:ℕ∞)+usedCells st+15
      rw [mem0];exact_mod_cast (show (bankRun L ω c j).cells.support.card≤otherBankCells c b.val+M+15 by omega)
    · have offset:j=a+btime+(j-(a+btime)):=by omega
      obtain ⟨i,hi,mem⟩:=memory (j-(a+btime)) (by omega)
      have bound:(otherBankCells z b.val:ℕ∞)≤(otherBankCells c b.val:ℕ∞)+10:=by exact_mod_cast other
      refine ⟨i,hi,?_⟩;rw [offset,runAdd,combined]
      calc _ ≤ _:=mem
           _ ≤ ((otherBankCells c b.val:ℕ∞)+10)+usedCells (run R η st i)+5:=add_le_add (add_le_add bound le_rfl) le_rfl
           _ = _:=by change _=(otherBankCells c b.val:ℕ∞)+usedCells (run R η st i)+(10+5);ac_rfl

open SnapshotArenas
private theorem writeRead {w b start i : ℕ} (f : (ℕ×ℕ)→₀BitVec w) (xs : List ℕ) (j : ℕ) :
    let g:=(xs.zipIdx j).foldl (fun (g : (ℕ×ℕ)→₀BitVec w) x=>g.update (b,start+x.2) (BitVec.ofNat w x.1)) f
    g (b,i)=if inSpan (start+j) xs.length i then BitVec.ofNat w (xs[i-(start+j)]?.getD 0) else f (b,i):=by
  induction xs generalizing f j with
  | nil=>simp [inSpan]
  | cons x xs ih=>
    simp only [List.zipIdx_cons,List.foldl_cons,List.length_cons]
    rw [ih]
    by_cases atHead:i=start+j
    · subst i;simp [inSpan,show ¬start+(j+1) ≤ start+j by omega]
    · have off : (b,i)≠(b,start+j):=by simpa using atHead
      rw [Finsupp.update_apply,if_neg off]
      by_cases inside:inSpan (start+(j+1)) xs.length i
      · have allIn:inSpan (start+j) (xs.length+1) i:=by unfold inSpan at *;omega
        have pred : i-(start+j)=(i-(start+(j+1)))+1:=by unfold inSpan at inside;omega
        simp [inside,allIn,pred]
      · have out:¬inSpan (start+j) (xs.length+1) i:=by unfold inSpan at *;omega
        simp [inside,out]
private theorem planCount (n : ℕ) (edits : List Op) : (TextScan.editPlans n edits).length=edits.length :=by
  induction edits generalizing n with
  | nil=>rfl
  | cons o os ih=>simp [TextScan.editPlans,ih]
private theorem planSnoc (n : ℕ) (edits : List Op) (o : Op) :
    TextScan.editPlans n (edits++[o])= TextScan.editPlans n edits++[TextScan.ofOp (edits.foldl TextScan.nextLength n) o] :=by
  induction edits generalizing n with
  | nil=>rfl
  | cons x xs ih=>simp [TextScan.editPlans,List.foldl_cons,ih]
private theorem wordsLength (f : List TextScan) : (TextScan.words f).length=2*f.length := by
  induction f with
  | nil => rfl
  | cons x xs ih => change (TextScan.words xs).length+2=2*(xs.length+1); omega
private theorem slotCongr {w a s : ℕ} {c d : Config w} {f : List TextScan} (h : ScanSlot c a s f)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ScanSlot d a s f := by
  have fit:=h.fits
  refine ⟨fit,(mem _ (by unfold inSpan; omega)).trans h.count,?_,?_⟩
  · intro j hj; have l:=hj; rw [wordsLength] at l
    exact (mem _ (by unfold inSpan; omega)).trans (h.data _ hj)
  · intro j hj hjs; exact (mem _ (by unfold inSpan; omega)).trans (h.slack _ hj hjs)
private theorem queueOther {w b tail i : ℕ} (f : (ℕ×ℕ)→₀BitVec w) (v : QueueSlot w)
    (ne1 : b≠queueBank) (ne2:b≠queueBank+1) (ne3:b≠queueBank+2) :
    queueWrite f queueBank tail v (b,i)=f (b,i):=by simp [queueWrite,Finsupp.update_apply,ne1,ne2,ne3]
private theorem extendLog {w base size n : ℕ} {c d : Config w} {xs : List Op} {o : Op}
    (h : EditArray c base size n xs) (room : 7*(xs.length+1)  ≤  size)
    (newSize:(TextScan.ofOp (xs.foldl TextScan.nextLength n) o).length=3)
    (write : let plan:=TextScan.ofOp (xs.foldl TextScan.nextLength n) o;let ws:=plan.length::TextScan.words plan;
      ∀ i,d.mem i=if inSpan (base+7*xs.length) ws.length i then BitVec.ofNat w (ws[i-(base+7*xs.length)]?.getD 0) else c.mem i) :
    EditArray d base size n (xs++[o]) :=by
  let p:=TextScan.ofOp (xs.foldl TextScan.nextLength n) o
  let ws:=p.length::TextScan.words p
  have plen:p.length=3:=newSize
  have wlen:ws.length=7:=by simp [ws,wordsLength,plen]
  change ∀ i,d.mem i=if inSpan (base+7*xs.length) ws.length i then BitVec.ofNat w (ws[i-(base+7*xs.length)]?.getD 0) else c.mem i at write
  have outside (i : ℕ) (no:¬inSpan (base+7*xs.length) 7 i):d.mem i=c.mem i:=by rw [write,if_neg (by rwa [wlen])]
  have get (j : ℕ) (hj:j<7) : d.mem (base+7*xs.length+j)=BitVec.ofNat w (ws[j]?.getD 0):=by
    rw [write,if_pos (by unfold inSpan;omega),Nat.add_sub_cancel_left]
  have newSlot:ScanSlot d (base+7*xs.length) 7 p:=by
    refine ⟨by omega,?_,?_,?_⟩
    · simpa [ws] using get 0 (by decide)
    · intro j hj;have wl:=wordsLength p;have addr:base+7*xs.length+1+j=base+7*xs.length+(j+1):=by omega
      rw [addr];simpa [ws] using get (j+1) (by omega)
    · intro j lo hi;omega
  obtain ⟨_,slots,tail⟩:=h
  have snoc:(xs++[o]).length=xs.length+1:=by simp
  refine ⟨by rwa [snoc],?_,?_⟩
  · intro j f hj
    rw [planSnoc] at hj
    by_cases below:j<xs.length
    · rw [List.getElem?_append_left (by rwa [planCount])] at hj
      apply slotCongr (slots j f hj);intro i inside;exact outside i (by unfold inSpan at *;omega)
    · rw [List.getElem?_append_right (by rw [planCount];omega),planCount] at hj
      by_cases eq:j=xs.length
      · subst j;have same:p=f:=Option.some.inj (by simpa using hj);rw [←same,Nat.mul_comm xs.length 7];exact newSlot
      · have oob:1  ≤  j-xs.length:=by omega
        rw [List.getElem?_eq_none (by simpa using oob)] at hj;contradiction
  · rw [snoc]
    intro i hi;rw [outside _ (by unfold inSpan;omega)]
    have val:=tail (7+i) (by omega)
    convert val using 2;omega


private theorem logged {w n base size tail : ℕ} (c : BankConfig w) (xs : List Op) (o : Op)
    (old : EditArray (workerView c 0) base size n xs) (room : 7*(xs++releasedEdit (some o)).length ≤ size)
    (vd : ∀ i,o=.del i → i<xs.foldl TextScan.nextLength n) :
    let cur:=xs.foldl TextScan.nextLength n;let next:=xs++releasedEdit (some o)
    let d:={c with cells:=staged c.cells o cur base xs.length tail}
    EditArray (workerView d 0) base size n next ∧
    ∀j,¬inSpan (base+7*xs.length) (7*(releasedEdit (some o)).length) j → d.cells (snapshotBank,j)=c.cells (snapshotBank,j):=by
  intro cur newEdits d
  have cells:d.cells=staged c.cells o cur base xs.length tail:=rfl
  constructor
  · cases o with
    | ins i x=>
      change EditArray (workerView d 0) base size n (xs++[Op.ins i x])
      apply extendLog old (by simpa [newEdits,releasedEdit] using room) (by rfl)
      dsimp only;intro j
      change d.cells (snapshotBank,j)=_
      rw [show d.cells=_ from cells,staged,queueOther _ _ (by decide : snapshotBank≠queueBank) (by decide : snapshotBank≠queueBank+1) (by decide : snapshotBank≠queueBank+2)]
      simpa only [snapshotWrite,isEdit,Nat.add_zero,if_true,cur,workerView] using writeRead (b:=snapshotBank) (start:=base+7*xs.length) (i:=j) c.cells ((TextScan.ofOp cur (.ins i x)).length::TextScan.words (TextScan.ofOp cur (.ins i x))) 0
    | del i=>
      have valid:i<cur:=vd i rfl
      change EditArray (workerView d 0) base size n (xs++[Op.del i])
      apply extendLog old (by simpa [newEdits,releasedEdit] using room) (by simp [TextScan.ofOp,show i<xs.foldl TextScan.nextLength n from valid])
      dsimp only;intro j
      change d.cells (snapshotBank,j)=_
      rw [show d.cells=_ from cells,staged,queueOther _ _ (by decide : snapshotBank≠queueBank) (by decide : snapshotBank≠queueBank+1) (by decide : snapshotBank≠queueBank+2)]
      simpa only [snapshotWrite,isEdit,Nat.add_zero,if_true,cur,workerView] using writeRead (b:=snapshotBank) (start:=base+7*xs.length) (i:=j) c.cells ((TextScan.ofOp cur (.del i)).length::TextScan.words (TextScan.ofOp cur (.del i))) 0
    | qry kind pat=>
      change EditArray (workerView d 0) base size n (xs++[]);rw [List.append_nil]
      have same:workerView d 0=workerView c 0:=by change d.cells=c.cells at cells;simp [workerView,cells]
      rw [same];exact old
  · intro j outside
    cases o with
    | ins i x=>
      rw [show d.cells=_ from cells,staged,queueOther _ _ (by decide : snapshotBank≠queueBank) (by decide : snapshotBank≠queueBank+1) (by decide : snapshotBank≠queueBank+2)]
      have bound:=writeRead (b:=snapshotBank) (start:=base+7*xs.length) (i:=j) c.cells ((TextScan.ofOp cur (.ins i x)).length::TextScan.words (TextScan.ofOp cur (.ins i x))) 0
      simpa [snapshotWrite,isEdit,wordsLength,TextScan.ofOp,show ¬inSpan (base+7*xs.length) 7 j from by simpa [releasedEdit] using outside] using bound
    | del i=>
      rw [show d.cells=_ from cells,staged,queueOther _ _ (by decide : snapshotBank≠queueBank) (by decide : snapshotBank≠queueBank+1) (by decide : snapshotBank≠queueBank+2)]
      have bound:=writeRead (b:=snapshotBank) (start:=base+7*xs.length) (i:=j) c.cells ((TextScan.ofOp cur (.del i)).length::TextScan.words (TextScan.ofOp cur (.del i))) 0
      simpa [snapshotWrite,isEdit,wordsLength,TextScan.ofOp,(show i<cur from vd i rfl),show ¬inSpan (base+7*xs.length) 7 j from by simpa [releasedEdit] using outside] using bound
    | qry kind pat=>change d.cells=c.cells at cells;rw [cells]

private theorem readWrite {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (b a : ℕ) (x : QueueSlot w)
    (i : ℕ) : queueRead (queueWrite f b a x) b i = if i=a then x else queueRead f b i := by
  cases x
  by_cases h : i=a
  · subst i; simp [queueRead,queueWrite,Finsupp.update_apply]
  · simp [queueRead,queueWrite,Finsupp.update_apply,h]

private theorem pushContents {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (b h : ℕ) (v : QueueSlot w)
    (xs : List (QueueSlot w)) (H : ∀ a, queueRead f b a = if h ≤ a then (xs[a-h]?).getD default else default)
    (i : ℕ) : queueRead (queueWrite f b (h+xs.length) v) b i =
       if h ≤ i then ((xs++[v])[i-h]?).getD default else default := by
  rw [readWrite]
  by_cases hi : h ≤ i
  · rw [if_pos hi]
    rcases lt_trichotomy i (h+xs.length) with hl | rfl | hg
    · simpa [if_neg (ne_of_lt hl),List.getElem?_append_left (by omega : i-h<xs.length),hi] using H i
    · simp
    · have hskip : ¬ i-h-xs.length=0 := by omega
      simp [if_neg (ne_of_gt hg),H,hi,List.getElem?_append_right (by omega : xs.length ≤ i-h),
        List.getElem?_eq_none (by omega : xs.length ≤ i-h),hskip]
  · have hn : i ≠ h+xs.length := by omega
    simp [hn,H,hi]

private theorem slotBase {w} (f:(ℕ×ℕ)→₀BitVec w) (xs:List (ℕ×ℕ)) (b base i : ℕ) (ne:b≠snapshotBank) :
    (xs.foldl (fun (g:(ℕ×ℕ)→₀BitVec w) (item:ℕ×ℕ)=>g.update (snapshotBank,base+item.2) (BitVec.ofNat w item.1)) f) (b,i)=f (b,i):=by
  induction xs generalizing f with
  | nil=>rfl
  | cons x xs ih=>simp only [List.foldl_cons,ih,Finsupp.update_apply,Prod.mk.injEq,ne,false_and,if_false]
private theorem nonqueue {w} (f:(ℕ×ℕ)→₀BitVec w) (o : Op) (n a m tail b j : ℕ)
    (b3:b≠3) (b4:b≠4) (b5:b≠5) (b6:b≠6):
    staged f o n a m tail (b,j)=f (b,j):=by
  cases o <;>simp only [staged,queueOther _ _ b4 b5 b6,snapshotWrite,slotBase _ _ _ _ _ b3]
private theorem queued {w} (c : BankConfig w) (o : Op) (n base count head : ℕ) (old : List Op)
    (h:∀i,queueRead c.cells queueBank i=if head ≤ i then ((old.map (ServiceBatch.slot w))[i-head]?).getD default else default):
    let tail:=head+old.length;let new:=old++releasedEdit (some o)
    ∀i,queueRead (staged c.cells o n base count tail) queueBank i=
      if head ≤ i then ((new.map (ServiceBatch.slot w))[i-head]?).getD default else default:=by
  intro tail new i
  let f:=snapshotWrite c.cells o n base count
  have same (a : ℕ):queueRead f queueBank a=queueRead c.cells queueBank a:=by
    simp [queueRead,f,snapshotWrite,slotBase _ _ _ _ _ (by decide : 4≠snapshotBank),slotBase _ _ _ _ _ (by decide : 5≠snapshotBank),slotBase _ _ _ _ _ (by decide : 6≠snapshotBank),queueBank]
  have prior a:queueRead f queueBank a=if head ≤ a then ((old.map (ServiceBatch.slot w))[a-head]?).getD default else default:=(same a).trans (h a)
  cases o with
  | ins j v=>simpa only [staged,tail,new,releasedEdit,List.map_append,List.map_cons,List.map_nil,List.length_map,ServiceBatch.slot] using pushContents f queueBank head (ServiceBatch.slot w (.ins j v)) (old.map (ServiceBatch.slot w)) prior i
  | del j=>simpa only [staged,tail,new,releasedEdit,List.map_append,List.map_cons,List.map_nil,List.length_map,ServiceBatch.slot] using pushContents f queueBank head (ServiceBatch.slot w (.del j)) (old.map (ServiceBatch.slot w)) prior i
  | qry q pat=>simpa [staged,snapshotWrite,isEdit,new,releasedEdit] using h i
private theorem viewExt {w} (c d : BankConfig w) (same:∀i,c.cells (snapshotBank,i)=d.cells (snapshotBank,i)):
    workerView c 0=workerView d 0:=by
  have eq:(fun i=>c.cells (snapshotBank,i))=(fun i=>d.cells (snapshotBank,i)):=funext same
  unfold workerView;rw [eq]

private theorem workerFrame {w} (R : Program) (h : History w) (s age : ℕ) (f : FrozenTask) (edits : List Op) (c d : BankConfig w)
    (old:h.AtAge R s age f edits c) (low:∀r∈([90,91,92,93,94,100,102]:List ℕ),d.cpu.mem r=c.cpu.mem r)
    (high:∀ i<seededSnapshot.length,d.cpu.mem (workerMarks R+i)=c.cpu.mem (workerMarks R+i))
    (words:∀i,d.cells (snapshotBank,i)=c.cells (snapshotBank,i)):h.AtAge R s age f edits d:=by
  obtain ⟨⟨a,b,c0,d0,e⟩,quota,ready,marks,data,log⟩:=old
  exact ⟨⟨(low _ (by decide)).trans a,(low _ (by decide)).trans b,(low _ (by decide)).trans c0,
      (low _ (by decide)).trans d0,(low _ (by decide)).trans e⟩,(low _ (by decide)).trans quota,(low _ (by decide)).trans ready,
      fun i hi=>(high i hi).trans (marks i hi),fun i hi=>(words i).trans (data i hi),viewExt d c words ▸ log⟩

private theorem initFrame {w} (R : Program) (k s slice age : ℕ) (η : ℕ→BitVec w) (bg : Fin 3) (tag : ℕ) (seen : ℕ→ℕ→ℕ)
    (past : List Op) (c d : BankConfig w) (old:InitializerAt R k s slice age η bg tag seen past c)
    (low:∀r∈([103,104,105,106,107]:List ℕ),d.cpu.mem r=c.cpu.mem r)
    (high:∀i<R.length,d.cpu.mem (sourceMarks R bg+i)=c.cpu.mem (sourceMarks R bg+i))
    (data:∀a,d.cells (bg.val,a)=c.cells (bg.val,a)) (coins:seen d.cpu.coinPos tag=seen c.cpu.coinPos tag) :
    InitializerAt R k s slice age η bg tag seen past d:=by
  have marked (x:Config w) (rep:LaneBank R bg seen tag c x):LaneBank R bg seen tag d x:=
    ⟨fun i hi=>(high i hi).trans (rep.1 i hi),fun a=>(data a).trans (rep.2.1 a),coins.trans rep.2.2⟩
  rcases old with ⟨flag,early,emp,live,rep,len,vals⟩|⟨flag,N,l,done,bit,y,st,closed,rep⟩
  · left;refine ⟨(low _ (by decide)).trans flag,early,emp,live,marked _ rep,len,vals.1,(low _ (by decide)).trans vals.2.1,?_⟩
    intro i hi;have bound:i<2:=by omega
    exact (low _ (by change 104+i∈_;interval_cases i <;>decide)).trans (vals.2.2 i hi)
  · exact Or.inr ⟨(low _ (by decide)).trans flag,N,l,done,bit,y,st,closed,marked y rep⟩
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

private theorem growTwo (n : ℕ) : n+1 ≤ 2^n:=by
  induction n with
  | zero=>decide
  | succ n ih=>rw [pow_succ];omega
private theorem roundRoom (cap slice k w : ℕ) (σ : List Op) (wide:(64+cap+slice)*widthReq k σ ≤ w) :
    12*widthReq k σ ≤ w ∧ 11 ≤ w ∧
    262144*(maxLen k σ+maxWord σ+1)+cap+slice+200 < 2^(w-5) ∧
    2^(w-1)=16*(2^(w-5)) ∧ 2^w=32*(2^(w-5)) :=by
  let u:=widthReq k σ
  have fit : maxLen k σ+maxWord σ+3 ≤ 2^u:=Nat.le_pow_clog (by decide : 1<2) _
  have un:2 ≤ u:=by by_contra nf;interval_cases u <;>norm_num at fit <;>omega
  have cheap:=Nat.mul_le_mul_right u (show 12 ≤ 64+cap+slice by omega)
  have ug:=Nat.mul_le_mul_right u (show 32 ≤ 64+cap+slice by omega)
  have cg:=Nat.mul_le_mul_left (64+cap+slice) (show 1 ≤ u by omega)
  change (64+cap+slice)*u ≤ w at wide
  have field:2^(u+20) ≤ 2^(w-6):=Nat.pow_le_pow_right (by decide) (by omega)
  have counter:2^(cap+slice+10) ≤ 2^(w-6):=Nat.pow_le_pow_right (by decide) (by simp only [Nat.mul_one] at cg;omega)
  have multiplier:=growTwo (cap+slice)
  rw [pow_add] at field counter;norm_num at field counter
  have step:2^(w-5)=2*(2^(w-6)):=by rw [show w-5=w-6+1 by omega,pow_succ,Nat.mul_comm]
  refine ⟨le_trans cheap wide,by omega,by omega,?_,?_⟩
  · rw [show w-1=(w-5)+4 by omega,pow_add];omega
  · calc 2^w=2^((w-5)+5):=by congr 1;omega
         _=32*2^(w-5):=by rw [pow_add];simp [Nat.mul_comm]
private theorem max_test (xs : List ℕ) (a b : ℕ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x∈xs,x ≤ b:=by
  induction xs generalizing a with
  | nil=>simp
  | cons x xs ih=>simp [ih,and_assoc]
private theorem boundSize (k : ℕ) (σ : List Op) (i : ℕ) (hi:i ≤ σ.length) :
    prefixSize k σ i ≤ maxLen k σ:=by
  have h:=((max_test _ _ _).mp (show maxLen k σ ≤ maxLen k σ from le_rfl))
  exact max_le (h.2 _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)) h.1
private theorem releasedClean (o : Op) : (releasedEdit (some o)).length ≤ 1 ∧ ∀ a∈releasedEdit (some o),keepsOp false a=true:=by
  cases o <;>simp [releasedEdit,keepsOp]
private theorem controllerEdits (k cap : ℕ) (σ : List Op) (j : ℕ) :
    let s:=(onlineReplay k cap σ j).1;s.logRev.length ≤ s.age ∧ ∀a∈s.queue.edits,keepsOp false a=true:=by
  let P:=fun p:ReplayController×ReplayGhost=>p.1.logRev.length ≤ p.1.age ∧ ∀a∈p.1.queue.edits,keepsOp false a=true
  have move (p : ReplayController×ReplayGhost) (o : Op) (prior:P p): P (replayTransition k cap p o):=by
    rcases prior with ⟨log,clean⟩
    obtain ⟨ln,arr⟩:=releasedClean o
    cases sw:p.1.switches with
    | true=>simp [P,replayTransition,ReplayController.advance,sw]
    | false=>
      simp only [P,replayTransition,ReplayController.advance,sw,Bool.false_eq_true,if_false,List.length_append]
      constructor
      · omega
      · intro a ha;have member:=List.mem_of_mem_drop ha
        rcases List.mem_append.mp member with l|r
        · exact clean a l
        · exact arr a r
  have sweep (ops : List Op) (p : ReplayController×ReplayGhost) (h:P p):P (ops.foldl (replayTransition k cap) p):=by
    induction ops generalizing p with
    | nil=>exact h
    | cons o ops ih=>exact ih _ (move _ o h)
  exact sweep _ _ (by simp [P,replayInitial,ReplayController.initial])

private abbrev runText (T : List ℕ) (os : List Op) := os.foldl (fun t o => o.apply t) T

private theorem valid_append (T : List ℕ) (a b : List Op) :
    ValidFrom T (a ++ b) ↔ ValidFrom T a ∧ ValidFrom (runText T a) b := by
  induction a generalizing T with
  | nil => simp [ValidFrom]
  | cons o a ih => simp [ValidFrom, ih, and_assoc, runText]

private theorem at_next (σ : List Op) {i : ℕ} (hi : i < σ.length) :
    textAt σ (i+1) = σ[i].apply (textAt σ i) := by
  rw [textAt, List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

private theorem valid_next {σ : List Op} (hv : ValidSeq σ) {i : ℕ} (hi : i < σ.length) :
    σ[i].Valid (textAt σ i) := by
  have H := (valid_append [] (σ.take i) (σ.drop i)).mp (by simpa [ValidSeq] using hv)
  have he : σ.drop i = σ[i] :: σ.drop (i+1) := List.drop_eq_getElem_cons hi
  rw [he] at H
  exact H.2.1

private theorem nextLen (T : List ℕ) (o : Op) : TextScan.nextLength T.length o = (o.apply T).length := by
  cases o with
  | qry q pat => rfl
  | del p =>
    by_cases h : p<T.length
    · simp [TextScan.nextLength,Op.apply,h,List.length_eraseIdx_of_lt h]
    · simp [TextScan.nextLength,Op.apply,h,List.eraseIdx_of_length_le (by omega : T.length≤p)]
  | ins p x => simp [TextScan.nextLength,Op.apply]; omega


private theorem foldLen (T : List ℕ) (xs : List Op) :
    xs.foldl TextScan.nextLength T.length=(xs.foldl (fun t o=>o.apply t) T).length:=by
  induction xs generalizing T with
  | nil=>rfl
  | cons o xs ih=>simp only [List.foldl_cons,nextLen];exact ih _
private theorem logLength (k cap : ℕ) (σ : List Op) (i u v : ℕ) (s : ReplayController) (g : ReplayGhost) (h:ControllerMatches k σ cap i u v s g) :
    s.frozen.view.length=s.baseLength ∧ s.logRev.reverse.foldl TextScan.nextLength s.baseLength=s.textLength:=by
  have base:s.frozen.view.length=s.baseLength:=by rw [h.frozen,h.baseLength]
  exact ⟨base,by rw [←base,foldLen,h.logMeaning,h.textLength]⟩
theorem lastSource {w : ℕ} (R : Program) (η : ℕ→BitVec w) (input : List ℕ) (ops : List (List ℕ))
    (x : List ℕ) (c : Config w) (hc:stateAt R η input ops ops.length=some c) : opStart R η input (ops++[x]) (ops.length+1)=some (feed c x) :=by
  have past:stateAt R η input (ops++[x]) ops.length=some c:=by simpa [stateAt] using hc
  simp [opStart,past]

private theorem wideMaxBounds (xs : List ℕ) (init : ℕ) (b : ℕ) : xs.foldl max init ≤ b ↔ init ≤ b ∧ ∀ x∈xs,x ≤ b :=by
  induction xs generalizing init with
  | nil=>simp
  | cons a xs ih=>simp [ih,and_assoc]
private theorem querySize (k : ℕ) (σ : List Op) (w i : ℕ) (κ : QKind) (pat : List ℕ)
    (fit:4*widthReq k σ ≤ w) (used:σ[i]?=some (.qry κ pat)) : 6 < 2^(w-1) ∧ pat.length+1 < 2^(w-1) :=by
  have usedOp:.qry κ pat∈σ:=List.mem_of_getElem? used
  have member:pat.length∈σ.flatMap Op.words:=List.mem_flatMap.mpr ⟨.qry κ pat,usedOp,by simp [Op.words]⟩
  have limit:pat.length ≤ maxWord σ:=(wideMaxBounds _ 0 (maxWord σ)).1 le_rfl |>.2 _ member
  let m:=maxLen k σ+maxWord σ+3;let width:=widthReq k σ
  have maxWordFits:m ≤ 2^width:=Nat.le_pow_clog (by decide : 1 < 2) m
  have three:3 ≤ m:=by dsimp [m];omega
  have minWidth:2 ≤ width:=by
    by_contra hf;interval_cases width <;>norm_num at maxWordFits <;>omega
  change 4*width ≤ w at fit
  have monotone:2^width ≤ 2^(w-1):=Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have eight:(8:ℕ) ≤ 2^(w-1):=by change 2^3 ≤ 2^(w-1);exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor <;> dsimp only [m] at maxWordFits <;>omega


private theorem sumFeeds {w : ℕ} (R : Program) (η : ℕ→BitVec w) (start : Option (Config w)) (xs ys : List (List ℕ)) :
    stateFrom R η start (xs++ys)=stateFrom R η (stateFrom R η start xs) ys :=by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (complete R η (feed c x))
private theorem sourceSucc {w : ℕ} (R : Program) (η : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ) (o : List ℕ)
    (hit:ops[j]?=some o) : stateAt R η inp ops (j+1)=(stateAt R η inp ops j).bind (fun c=>complete R η (feed c o)) :=by
  obtain ⟨bound,same⟩:=List.getElem?_eq_some_iff.mp hit
  unfold stateAt;rw [List.take_succ_eq_append_getElem bound,sumFeeds,same]
  cases stateFrom R η (complete R η (initConfig w inp)) (ops.take j) with
  | none=>rfl
  | some d=>simp only [Option.bind_some,stateFrom];cases complete R η (feed d o) <;>rfl
private theorem finiteSource {w : ℕ} (R : Program) (η : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ)
    (s : Config w) (start:opStart R η inp ops j=some s) (finite:opTime R η inp ops j≠⊤) :∃ y,complete R η s=some y:=by
  change (match opStart R η inp ops j with | some x=>time R η x | none=>⊤)≠⊤ at finite
  rw [start] at finite;change time R η s≠⊤ at finite
  by_cases good:∃ n,IsCompleted R (run R η s n)
  · exact ⟨_,dif_pos good⟩
  · have dead:∀ j,¬IsCompleted R (run R η s j):=fun j h=>good ⟨j,h⟩
    exact (finite (by simp [time,dead])).elim

private theorem tagDiff (k : ℕ) (σ : List Op) (i : ℕ) :
    (liveScript k σ (i+1)).tag≠(backgroundScript k σ (i+1)).tag:=by
  have order (j : ℕ):let v:=phaseStarts k σ j;v.1 ≤ v.2 ∧ v.2 ≤ j ∧ (v.2=0 ∨ v.1<v.2):=by
    induction j with
    | zero=>simp [phaseStarts]
    | succ j ih=>
      obtain ⟨u,v,eq⟩:∃u v,phaseStarts k σ j=(u,v):=⟨_,_,(Prod.eta _).symm⟩
      simp only [eq] at ih
      simp only [phaseStarts,eq]
      split <;>simp_all <;>omega
  obtain ⟨u,v,eq⟩:∃u v,phaseStarts k σ i=(u,v):=⟨_,_,(Prod.eta _).symm⟩
  have h:=order i;rw [eq] at h
  simp only [liveScript,backgroundScript,Nat.add_sub_cancel,eq];split <;>omega
private theorem sourceRanges (R : Program) (a b : Fin 3) (neq:a≠b) (j : ℕ) (hj:j<R.length) :
    sourceMarks R a+j<sourceMarks R b ∨ sourceMarks R b+R.length ≤ sourceMarks R a+j:=by
  fin_cases a <;>fin_cases b <;>simp [sourceMarks] at * <;>omega
private theorem workerHigh (R : Program) (b : Fin 3) (j : ℕ) :
    sourceMarks R b+R.length ≤ workerMarks R+j:=by fin_cases b <;>simp [sourceMarks,workerMarks] <;>omega
private theorem sourceLow (R : Program) (b : Fin 3) (j : ℕ) (hj:j<R.length) :
    sourceMarks R b+j<workerMarks R:=by fin_cases b <;>simp [sourceMarks,workerMarks] <;>omega
theorem bankKeyEq {w : ℕ} (a b : BankConfig w) (g : ℕ) (same:∀i,a.cells (g,i)=b.cells (g,i)):
    bankKeys a g=bankKeys b g:=by
  have key (z : BankConfig w) (i : ℕ):i∈bankKeys z g ↔ z.cells (g,i)≠0:=by
    unfold bankKeys;simp [Finset.mem_image,Prod.exists,Finsupp.mem_support_iff]
  ext i;rw [key,key,same]
private theorem workerAdd {w} (R : Program) (h : History w) (s age:ℕ) (f : FrozenTask) (edits added : List Op) (c d : BankConfig w)
    (old:h.AtAge R s age f edits c) (low:∀r∈([90,91,92,93,94,100,102]:List ℕ),d.cpu.mem r=c.cpu.mem r)
    (high:∀ i<seededSnapshot.length,d.cpu.mem (workerMarks R+i)=c.cpu.mem (workerMarks R+i))
    (words:∀i,¬inSpan (physical w h.swapped).active (physical w h.swapped).size i → d.cells (snapshotBank,i)=c.cells (snapshotBank,i))
    (newLog:EditArray (workerView d 0) (physical w h.swapped).active (physical w h.swapped).size f.view.length added) :
    h.AtAge R s age f added d:=by
  obtain ⟨⟨a,b,c0,d0,e⟩,quota,ready,marks,data,_⟩:=old
  exact ⟨⟨(low _ (by decide)).trans a,(low _ (by decide)).trans b,(low _ (by decide)).trans c0,
      (low _ (by decide)).trans d0,(low _ (by decide)).trans e⟩,(low _ (by decide)).trans quota,(low _ (by decide)).trans ready,
      fun i hi=>(high i hi).trans (marks i hi),fun i hi=>(words i hi).trans (data i hi),newLog⟩

structure LivePhase {w : ℕ} (R : Program) (cap slice k : ℕ) (σ : List Op) (last i : ℕ) (ω v : ℕ→BitVec w)
    (o : Op) (s : ReplayController) (g : ReplayGhost) (A B : ReplayScript) (seen : ℕ→ℕ→ℕ) (c : BankConfig w) : Prop where
  pc : c.cpu.pc=address R cap slice .liveDone
  input : c.cpu.input=[]
  reach : ∃ t,(hostTick (program R cap slice) (σ.map Op.words) last ω)^[t] (initialCursor w k)=⟨i+1,c⟩
  fixed : ∀r n,(r,n)∈phaseFixed k cap slice w → c.cpu.mem r=BitVec.ofNat w n
  clock : NativeClockHeader c s
  length : c.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength s.textLength o)
  openCount : c.cpu.mem Reg.openCount=BitVec.ofNat w (s.logRev.reverse++releasedEdit (some o)).length
  frozenCount : c.cpu.mem Reg.frozenCount=BitVec.ofNat w s.frozen.logRev.length
  base : c.cpu.mem Reg.baseLength=BitVec.ofNat w s.baseLength
  cursor : c.cpu.mem Reg.snapCursor=BitVec.ofNat w s.queue.cursor
  limit : c.cpu.mem Reg.snapLimit=BitVec.ofNat w (2*s.baseSize-s.baseLength)
  worker : ∃ h:History w,h.previousScale=prefixSize k σ A.start ∧ h.Launch k σ s.frozen s.baseSize ∧
    h.AtAge R s.baseSize s.age s.frozen (s.logRev.reverse++releasedEdit (some o)) c
  init : InitializerAt R k s.baseSize slice s.age (laneWords B.tag v) s.roles.background B.tag seen g.background c
  live : ∃ x,stateAt R (laneWords A.tag v) [k,prefixSize k σ A.start] ((g.live++[o]).map Op.words) (g.live++[o]).length=some x ∧
    IsCompleted R x ∧ LaneBank R s.roles.live seen A.tag c x
  queue : let next:=s.queue.edits++releasedEdit (some o)
    ∃ h,h+next.length=(s.logRev.reverse++releasedEdit (some o)).length ∧
      c.cpu.mem Reg.head=BitVec.ofNat w h ∧ c.cpu.mem Reg.tail=BitVec.ofNat w (h+next.length) ∧
      ∀ a,queueRead c.cells queueBank a=if h ≤ a then ((next.map (ServiceBatch.slot w))[a-h]?).getD default else default
  sweep : c.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota (retiredCells (program R cap slice) ω k σ B.start) (phaseLength s.baseSize))
  retired : (bankKeys c s.roles.retired.val).card=retiredCells (program R cap slice) ω k σ B.start-
    sweptSlots (retiredCells (program R cap slice) ω k σ B.start) (phaseLength s.baseSize) s.age
  beyond : ∀b>6,∀a,c.cells (b,a)=0

private theorem fixedOK (k cap slice w r n:ℕ) (member:(r,n)∈phaseFixed k cap slice w) :
    2 ≤ r ∧ (r<16 ∨ 22 ≤ r) ∧ r<128 ∧ r∉([3,24,25,65,68,69,70,96]:List ℕ):=by
  simp [phaseFixed] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>rcases h with ⟨rfl,_⟩ <;>decide
private theorem appendEnd {w : ℕ} (R : Program) (η : ℕ→BitVec w) (input : List ℕ) (ops : List Op) (o : Op) (x y : Config w)
    (atX:stateAt R η input (ops.map Op.words) ops.length=some x) (next:complete R η (feed x o.words)=some y) :
    stateAt R η input ((ops++[o]).map Op.words) (ops++[o]).length=some y:=by
  have prior:stateAt R η input ((ops++[o]).map Op.words) ops.length=some x:=by
    have base :=atX;change stateFrom R η (complete R η (initConfig w input)) ((ops.map Op.words).take ops.length)=some x at base
    rw [List.take_of_length_le (by simp)] at base;simpa [stateAt] using base
  have get:((ops++[o]).map Op.words)[ops.length]?=some o.words:=by simp
  rw [List.length_append,List.length_singleton,sourceSucc R η input ((ops++[o]).map Op.words) ops.length o.words get,prior,Option.bind_some];exact next
private theorem stageBudget {w} (k cap slice : ℕ) (σ : List Op) (wide:(64+cap+slice)*widthReq k σ ≤ w)
    (s : ReplayController) (fit:s.baseSize ≤ maxLen k σ) (age:s.age < phaseLength s.baseSize):
    max (phaseLength s.baseSize) (2*(s.age+1))<2^(w-1) ∧ History.quota s.baseSize+s.quota cap+2<2^(w-1) ∧ max 6 (max slice (s.quota cap))<2^(w-1):=by
  obtain ⟨_,_,room,sg,_⟩:=roundRoom cap slice k w σ wide
  have l:Nat.clog 2 s.baseSize ≤ s.baseSize:=Nat.clog_le_of_le_pow (by have :=growTwo s.baseSize;omega)
  have quota:s.quota cap ≤ cap:=by unfold ReplayController.quota;split <;>omega
  unfold History.quota phaseLength at *
  omega
theorem liveFromBoundary (cst : ℝ) (e cap : ℕ) (flush : Flushes cap) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (core : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) (ingress : ReplayIngressSpec) (K:ℝ) (slice k d : ℕ) (R:Program)
    (σ : List Op) (hk:1 ≤ k) (valid:ValidSeq σ) (last i w:ℕ) (hi:i<last) (hlast:last ≤ σ.length)
    (wide:(64+cap+slice)*widthReq k σ ≤ w) (adm:2*d*widthReq k σ ≤ w) (ω v:ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (c : BankConfig w) (o:Op) (got:σ[i]?=some o) :
    let L:=program R cap slice;let A:=liveScript k σ (i+1);let B:=backgroundScript k σ (i+1);let p:=onlineReplay k cap σ i
    let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen;let start:=bankFeed c o.words
    bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i)=some c →
    PhysicalBoundary cst e K R cap slice k σ last i ω v c → OperationReturns L R k d ω v start →
    ∃ t,let d:=bankRun L ω start t;LivePhase R cap slice k σ last i ω v o p.1 p.2 A B seen d ∧
      (∀ j ≤ t,¬BankCompleted L (bankRun L ω start j)) ∧ ∃ x y, ∃ N : ℕ,
      stateAt R (laneWords A.tag v) [k,prefixSize k σ A.start] (p.2.live.map Op.words) p.2.live.length=some x ∧
      complete R (laneWords A.tag v) (feed x o.words)=some y ∧
      (N:ℕ∞)=time R (laneWords A.tag v) (feed x o.words) ∧ t≤54+(N+1)*(R.length+25) ∧
      ∀ j ≤ t,∃ a ≤ N,((bankRun L ω start j).cells.support.card:ℕ∞)≤(otherBankCells start p.1.roles.live.val:ℕ∞)+usedCells (run R (laneWords A.tag v) (feed x o.words) a)+15:=by
  classical
  intro L A B p seen start prior boundary returning
  let s:=p.1;let g:=p.2;let η:=laneWords A.tag v;let size:=prefixSize k σ A.start
  have math:=online_fifo_controller k cap σ (flush k hk σ valid) i (by omega)
  have consistent:ControllerMatches k σ cap i (phaseStarts k σ i).1 (phaseStarts k σ i).2 s g:=math.1
  have hist:g.live++[o]=A.history:=(math.2 o got).1
  have atOp:i<σ.length:=by omega
  have bStart:B.start=(phaseStarts k σ i).2:=rfl
  have asBg:B.tag≠A.tag:=(tagDiff k σ i).symm
  have scale:s.baseSize=prefixSize k σ B.start:=consistent.baseSize
  have scaleFits:s.baseSize ≤ maxLen k σ:=consistent.baseSize ▸ boundSize k σ _ (by have :=consistent.started;omega)
  have age:s.age<phaseLength s.baseSize:=by rw [consistent.age,consistent.baseSize];exact consistent.beforeEnd
  have clen:=logLength k cap σ i _ _ s g consistent
  obtain ⟨logLen,clean⟩:=controllerEdits k cap σ i
  change s.logRev.length ≤ s.age at logLen
  have val:o.Valid (textAt σ i):=by have :=valid_next valid atOp;rw [ (List.getElem?_eq_some_iff.mp got).2] at this;exact this
  have vi j a (h:o=.ins j a):j ≤ s.textLength:=by rw [h] at val;rw [consistent.textLength];exact val
  have vd j (h:o=.del j):j<s.textLength:=by rw [h] at val;rw [consistent.textLength];exact val
  obtain ⟨weak,fixed,⟨h,old,launch,preserved⟩,init,cFrozen,cLimit,⟨head,headLen,heap⟩,sQuota,rCount,_,_,non⟩:=boundary
  obtain ⟨pc,empty,boot,one,zero,two,clock,cLen,cBase,cOpen,cCur,_,⟨x,atX,closed,bank⟩,_⟩:=weak
  change NativeClockHeader c s at clock
  change h.AtAge R s.baseSize s.age s.frozen s.logRev.reverse c at preserved
  change head+s.queue.edits.length=s.logRev.length at headLen
  let a:=physical w h.swapped;let openEdits:=s.logRev.reverse;let add:=releasedEdit (some o);let logs:=openEdits++add;let pending:=s.queue.edits++add
  let b:=s.roles.live;let base:=a.active;let tail:=head+s.queue.edits.length
  have num:=(releasedClean o).1
  obtain ⟨small,_,room,sg,full⟩:=roundRoom cap slice k w σ wide
  have layout:a.size=2^(w-5) ∧ a.active ≤ 5*2^(w-5) ∧ a.result ≤ 2*2^(w-5):=by
    cases t:h.swapped <;>simp [a,physical,t]
  have room2:7*logs.length ≤ a.size ∧ base+7*openEdits.length+7<2^w ∧ tail+1<2^w:=by
    have bd:s.age ≤ maxLen k σ:=by unfold phaseLength at age;omega
    simp only [logs,openEdits,add,List.length_reverse,List.length_append,base,tail];omega
  have lastGet: (σ.map Op.words)[i]?=some o.words:=by simp [List.getElem?_map,got]
  have entered:bankStart L ω [k] (σ.map Op.words) (i+1)=some start:=by simp [bankStart,prior,lastGet,start]
  have here:∃r,(hostTick L (σ.map Op.words) last ω)^[r] (initialCursor w k)=⟨i+1,start⟩:=
    (native_fifo_host_input_timeline L ω [k] (σ.map Op.words) last (by simpa using hlast)).2.1 (i+1) (by omega) start entered
  have active:ScriptAdmissible k σ d w i A:=(canonical_replay_scripts k σ valid d w (i+1) adm (by omega)).1
  have initOK:RestrictedSeq k size A.history:=(phase_history_bounds k hk σ A.history A.start A.pivot i active.schedule active.activeFrom active.activeUntil).1
  have can:(∃y,complete R η (feed x o.words)=some y) ∨ ∃j,BankCompleted L (bankRun L ω start j):=by
    rcases returning with good|observed
    · left;have opr:opStart R η [k,size] (A.history.map Op.words) A.history.length=some (feed x o.words):=by
        rw [←hist];simp only [List.map_append,List.map_cons,List.map_nil,List.length_append,List.length_singleton]
        have source:=lastSource R η [k,size] (g.live.map Op.words) o.words x (by simpa using atX)
        simpa using source
      exact finiteSource R η _ _ _ _ opr (good A.tag size A.history initOK active.width _ le_rfl)
    · exact Or.inr observed
  have wraw:6<2^(w-1) ∧ (rawInput o).length+1<2^(w-1):=by
    cases o with
    | ins j v | del j=>change 6<2^(w-1) ∧ 0+1<2^(w-1);omega
    | qry q pat=>exact querySize k σ w i q pat (by omega) got
  obtain ⟨t,y,ep,din,rd,done,endY,ly,output,counts,untouched,len,numOpen,numTail,banks,regs,N,thisY,sourceTime,price,peak⟩:=
    ingressLive linked scan core jobs ingress R cap slice k σ last (i+1) o b ω v start x s.textLength base openEdits.length tail paired here bank can
      pc rfl cLen clock.2.2.1 one zero two (fixed 85 3 (by simp [phaseFixed])) (fixed 87 7 (by simp [phaseFixed]))
      preserved.pointers.2.2.2.1 (by change c.cpu.mem Reg.openCount=BitVec.ofNat w openEdits.length; rw [show openEdits.length=s.logRev.length by simp [openEdits]];exact cOpen) (by change c.cpu.mem Reg.tail=BitVec.ofNat w (head+s.queue.edits.length);have f:=heap.2.1;change c.cpu.mem Reg.tail=BitVec.ofNat w (head+(s.queue.edits.map (editSlot w)).length) at f;simpa only [List.length_map] using f) (fixed 66 1 (by simp [phaseFixed]))
      room2.2.1 room2.2.2 wraw.1 wraw.2 vi vd
  let z:=bankRun L ω start t
  have boundH:128 ≤ sourceMarks R b:=by simp [sourceMarks]
  have low (r : ℕ) (lo:2 ≤ r) (range:r<16 ∨ 22 ≤ r) (hi:r<128) (ok:r∉([3,24,25,65,68,69,70,96]:List ℕ)) :
      z.cpu.mem r=c.cpu.mem r:=regs r lo range ok (Or.inl (by omega))
  have cp (r n : ℕ) (mem:(r,n)∈phaseFixed k cap slice w):z.cpu.mem r=BitVec.ofNat w n:=by
    obtain ⟨lo,normal,hi,ok⟩:=fixedOK _ _ _ _ _ _ mem;exact (low r lo normal hi ok).trans (fixed r n mem)
  have effect (j : ℕ) (ne:j≠b.val) (i : ℕ):z.cells (j,i)=staged c.cells o s.textLength base openEdits.length tail (j,i):=banks j ne i
  have backB:s.roles.background≠b:=consistent.distinct.1.symm
  have retB:s.roles.retired≠b:=consistent.distinct.2.2
  have bankFrame (g : Fin 3) (neq:g≠b) (j : ℕ):z.cells (g.val,j)=c.cells (g.val,j):=
    (effect _ (by intro eq;exact neq (Fin.ext eq)) j).trans (stagedSource _ _ _ _ _ _ g j)
  have dir (r : ℕ) (hr:r∈([90,91,92,93,94,100,102]:List ℕ)):z.cpu.mem r=c.cpu.mem r:=by
    apply low <;>simp at hr ⊢ <;>omega
  have wm (i : ℕ) (_:i<seededSnapshot.length):z.cpu.mem (workerMarks R+i)=c.cpu.mem (workerMarks R+i):=by
    have lowW:128 ≤ workerMarks R:=by simp [workerMarks]
    exact regs _ (by omega) (by omega) (by simp;omega) (Or.inr (workerHigh R b i))
  have data3:=effect snapshotBank (by change 3≠b.val;omega)
  have stxt:openEdits.foldl TextScan.nextLength s.frozen.view.length=s.textLength:=by rw [clen.1];exact clen.2
  let stagedCfg:BankConfig w:={c with cells:=staged c.cells o s.textLength base openEdits.length tail}
  have mask:∀j,z.cells (snapshotBank,j)=stagedCfg.cells (snapshotBank,j):=data3
  have newLog:=logged (base:=base) (size:=a.size) (n:=s.frozen.view.length) (tail:=tail) c openEdits o preserved.log room2.1 (fun i ho=>stxt ▸ vd i ho)
  change EditArray (workerView {c with cells:=staged c.cells o (openEdits.foldl TextScan.nextLength s.frozen.view.length) base openEdits.length tail} 0) base a.size s.frozen.view.length logs ∧ _ at newLog
  rw [stxt] at newLog
  have updated:h.AtAge R s.baseSize s.age s.frozen logs z:=by
    apply workerAdd R h _ _ _ _ _ c z preserved dir wm _ (viewExt z stagedCfg mask ▸ newLog.1)
    intro j outside
    have notIn:¬inSpan (base+7*openEdits.length) (7*add.length) j:=by
      have total:=room2.1;change 7*(openEdits++add).length ≤ a.size at total;rw [List.length_append] at total
      change ¬inSpan base a.size j at outside;unfold inSpan at *;omega
    exact (mask j).trans (newLog.2 j notIn)
  have background:InitializerAt R k s.baseSize slice s.age (laneWords B.tag v) s.roles.background B.tag seen g.background z:=by
    apply initFrame R _ _ _ _ _ _ _ _ _ c z init _ _ (bankFrame _ backB) (counts B.tag asBg)
    · intro r hr;apply low <;>simp at hr ⊢ <;>omega
    · intro i hi;have high:128 ≤ sourceMarks R s.roles.background:=by simp [sourceMarks]
      exact regs (sourceMarks R s.roles.background+i) (by omega) (by omega) (by simp;omega) (sourceRanges R s.roles.background b backB i hi)
  have clockZ:NativeClockHeader z s:=by
    obtain ⟨age,rounds,live,bg,ret,size⟩:=clock
    exact ⟨(low _ (by decide) (by decide) (by decide) (by decide)).trans age,(low _ (by decide) (by decide) (by decide) (by decide)).trans rounds,
      (low _ (by decide) (by decide) (by decide) (by decide)).trans live,(low _ (by decide) (by decide) (by decide) (by decide)).trans bg,
      (low _ (by decide) (by decide) (by decide) (by decide)).trans ret,(low _ (by decide) (by decide) (by decide) (by decide)).trans size⟩
  have heapOld (i : ℕ):queueRead c.cells queueBank i=if head ≤ i then ((s.queue.edits.map (ServiceBatch.slot w))[i-head]?).getD default else default:=heap.2.2.2.2 i
  have qword (a : ℕ):queueRead z.cells queueBank a=queueRead stagedCfg.cells queueBank a:=by
    unfold queueRead;change (⟨z.cells (4,a),z.cells (5,a),z.cells (6,a)⟩:QueueSlot w)=_
    rw [effect 4 (by omega),effect 5 (by omega),effect 6 (by omega)]
  have offset:head+pending.length=logs.length:=by simp [pending,logs,openEdits];omega
  have append:(isEdit o).toNat=add.length:=by cases o <;>rfl
  have rep:LivePhase R cap slice k σ last i ω v o s g A B seen z:=by
    refine ⟨ep,din,rd,cp,clockZ,len,?_,(low _ (by decide) (by decide) (by decide) (by decide)).trans cFrozen,
      (low _ (by decide) (by decide) (by decide) (by decide)).trans cBase,(low _ (by decide) (by decide) (by decide) (by decide)).trans cCur,
      (low _ (by decide) (by decide) (by decide) (by decide)).trans cLimit,⟨h,old,launch,updated⟩,background,
      ⟨y,appendEnd R η [k,size] g.live o x y atX done,endY,ly⟩,?_,(low _ (by decide) (by decide) (by decide) (by decide)).trans sQuota,?_,?_⟩
    · change z.cpu.mem Reg.openCount=BitVec.ofNat w logs.length;simpa only [append,logs,List.length_append] using numOpen
    · refine ⟨head,offset,(low _ (by decide) (by decide) (by decide) (by decide)).trans heap.1,?_,fun a=>(qword a).trans (queued c o s.textLength base openEdits.length head s.queue.edits heapOld a)⟩
      change z.cpu.mem Reg.tail=BitVec.ofNat w (head+pending.length)
      simpa only [append,pending,List.length_append,tail,Nat.add_assoc] using numTail
    · exact (congrArg Finset.card (bankKeyEq z c _ (bankFrame _ retB))).trans rCount
    · intro j hj a;exact (effect j (by omega) a).trans ((nonqueue _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)).trans (non j hj a))
  exact ⟨t,rep,untouched,x,y,N,atX,done,sourceTime,price,peak⟩

theorem serviceFromLive (_cst : ℝ) (_e cap : ℕ) (flush : Flushes cap) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (core : StreamingJobStepSpec) (worker : SourceCoroutineSpec) (snapshot : FrozenSnapshotSpec) (slice k d : ℕ) (R:Program)
    (σ : List Op) (hk:1 ≤ k) (valid:ValidSeq σ) (last i w:ℕ) (hi:i<last) (hlast:last ≤ σ.length)
    (wide:(64+cap+slice)*widthReq k σ ≤ w) (adm:2*d*widthReq k σ ≤ w) (ω v:ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (z : BankConfig w) (o:Op) (_got:σ[i]?=some o) :
    let L:=program R cap slice;let A:=liveScript k σ (i+1);let B:=backgroundScript k σ (i+1);let p:=onlineReplay k cap σ i
    let s:=p.1;let g:=p.2;let η:=laneWords B.tag v;let scale:=s.baseSize;let init:=initConfig w [k,scale]
    let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
    LivePhase R cap slice k σ last i ω v o s g A B seen z → OperationReturns L R k d ω v z →
    ∃ (credit work ini n : ℕ),let l:=bankRun L ω z credit;let m:=bankRun L ω l work;let d:=bankRun L ω m ini
      ServiceBoundary R cap slice k σ last i ω v o d ∧
      credit ≤ 10 ∧ work ≤ 300*(History.quota scale+2) ∧ n ≤ ini ∧ ini ≤ (n+1)*(R.length+48) ∧
      (∀N,IsCompleted R (run R η init N) → N ≤ History.first scale*slice → n ≤ slice) ∧
      (∀j ≤ credit,(bankRun L ω z j).cells.support.card ≤ z.cells.support.card) ∧
      (∀j ≤ work,((bankRun L ω l j).cells.support.card:ℕ∞) ≤ (otherBankCells l snapshotBank:ℕ∞)+
        (147+4*s.frozen.base.length+7*s.frozen.logRev.length+45*(2^Nat.clog 2 s.frozen.logRev.length)+7*(s.logRev.reverse++releasedEdit (some o)).length+1:ℕ)) ∧
      (∀j ≤ ini,(bankRun L ω m j).cells.support.card ≤ m.cells.support.card ∨ ∃x ≤ n,((bankRun L ω m j).cells.support.card:ℕ∞) ≤
        (otherBankCells m s.roles.background.val:ℕ∞)+usedCells (run R η init (s.age*slice+x))+1) ∧
      (∀j ≤ credit+work+ini,¬BankCompleted L (bankRun L ω z j)) ∧ l.cells=z.cells ∧
      (∀b≠snapshotBank,∀ a,m.cells (b,a)=l.cells (b,a)) ∧
      ∃ h:History w,h.previousScale=prefixSize k σ A.start ∧ h.Launch k σ s.frozen scale ∧ h.AtAge R scale (s.age+1) s.frozen (s.logRev.reverse++releasedEdit (some o)) m :=by
  classical
  intro L A B p s g η scale init seen old returning
  let loc:=address R cap slice;let bg:=s.roles.background;let live:=s.roles.live;let svc:=s.quota cap;let logs:=s.logRev.reverse++releasedEdit (some o)
  let pend:=s.queue.edits++releasedEdit (some o)
  have ctl:ControllerMatches k σ cap i (phaseStarts k σ i).1 (phaseStarts k σ i).2 s g:=(online_fifo_controller k cap σ (flush k hk σ valid) i (by omega)).1
  have bStart:B.start=(phaseStarts k σ i).2:=rfl
  have scaleB:scale=prefixSize k σ B.start:=ctl.baseSize
  have range:scale ≤ maxLen k σ:=scaleB ▸ boundSize k σ _ (by have :=ctl.started;rw [bStart];omega)
  have age:s.age<phaseLength scale:=by rw [ctl.age,scaleB];exact ctl.beforeEnd
  obtain ⟨clockRoom,workerRoom,initRoom⟩:=stageBudget k cap slice σ wide s range age
  obtain ⟨w12,_,big,sign,full⟩:=roundRoom cap slice k w σ wide
  obtain ⟨h,hs,launch,prior⟩:=old.worker
  obtain ⟨credit,hcredit,atL,newLen,svcWord,regs1,bank1,inp1,out1,pos1,pfx1⟩:=(native_fifo_round_credit linked R cap slice w ω).1 z s old.pc
    (old.fixed 81 0 (by simp [phaseFixed])) (old.fixed 4 1 (by simp [phaseFixed])) (old.fixed 5 0 (by simp [phaseFixed])) old.clock.2.1 old.clock.1
    (old.fixed 83 cap (by simp [phaseFixed])) clockRoom
  let l:=bankRun L ω z credit
  have after1:h.AtAge R scale s.age s.frozen logs l:=by
    apply workerFrame R h _ _ _ _ z l prior
    · intro r hr;exact regs1 r (by simp at hr ⊢;omega)
    · intro j _
      have hi:128 ≤ workerMarks R:=by simp [workerMarks]
      exact regs1 (workerMarks R+j) (by simp;omega)
    · intro j;exact congrArg (fun f:(ℕ×ℕ)→₀BitVec w=>f (snapshotBank,j)) bank1
  obtain ⟨work,hw,atM,worker2,banks2,regs2,inp2,out2,pos2,pfx2⟩:=native_fifo_advances_snapshot_history linked worker cap flush R slice k w σ w12 h s logs ω l launch after1 atL
    ((regs1 _ (by decide)).trans (old.fixed 4 1 (by simp [phaseFixed]))) ((regs1 _ (by decide)).trans (old.fixed 5 0 (by simp [phaseFixed]))) svcWord workerRoom
  let m:=bankRun L ω l work
  have combined:bankRun L ω z (credit+work)=m:=runAdd L ω z credit work
  have midOpen:¬BankCompleted L m:=(pfx2 work le_rfl).1
  have reachedM:∃t,(hostTick L (σ.map Op.words) last ω)^[t] (initialCursor w k)=⟨i+1,m⟩:=by
    obtain ⟨j,atZ⟩:=old.reach
    refine ⟨credit+work+j,?_⟩;rw [Function.iterate_add_apply,atZ,hostUntil L ω (σ.map Op.words) last (i+1) z (credit+work) (fun j hj=>noEarly L ω z _ (combined▸midOpen) j hj.le),combined]
  have lowW:128 ≤ workerMarks R:=by simp [workerMarks]
  have lowB:128 ≤ sourceMarks R bg:=by simp [sourceMarks]
  have regsM (r : ℕ) (lo:2 ≤ r) (hi:r<128) (free:r∉([24,102,108]:List ℕ)):m.cpu.mem r=l.cpu.mem r:=
    regs2 r lo (by change r≠24;simp at free;omega) (by change r≠108;simp at free;omega) (by change r≠102;simp at free;omega) (Or.inl (by omega))
  have fromZ (r : ℕ) (lo:2 ≤ r) (hi:r<128) (free:r∉([24,35,102,108,109]:List ℕ)):m.cpu.mem r=z.cpu.mem r:=
    (regsM r lo hi (by simp at free ⊢;omega)).trans (regs1 r (by simp at free ⊢;omega))
  have ms:svc=0 ∨ 0<svc:=by omega
  have initM:InitializerAt R k scale slice s.age η bg B.tag seen g.background m:=by
    apply initFrame R _ _ _ _ _ _ _ _ _ z m old.init
    · intro r hr;apply fromZ <;>simp at hr ⊢ <;>omega
    · intro j hj;exact (regs2 _ (by omega) (by change _≠24;omega) (by change _≠108;omega) (by change _≠102;omega) (Or.inl (sourceLow R bg j hj))).trans (regs1 _ (by simp;omega))
    · intro j;have f:=banks2 bg.val (by change bg.val≠3;omega) j;exact f.trans (congrArg (fun a:(ℕ×ℕ)→₀BitVec w=>a (bg.val,j)) bank1)
    · have eq:m.cpu.coinPos=z.cpu.coinPos:=pos2.trans pos1;exact congrArg (fun x=>seen x B.tag) eq
  have goodM:(∃y,complete R η init=some y) ∨ ∃j,BankCompleted L (bankRun L ω m j):=by
    rcases returning with good|looking
    · left
      have canon:ScriptAdmissible k σ d w i B:=(canonical_replay_scripts k σ valid d w (i+1) adm (by omega)).2.1
      have ok:RestrictedSeq k (prefixSize k σ B.start) B.history:=(phase_history_bounds k hk σ B.history B.start B.pivot i canon.schedule canon.activeFrom canon.activeUntil).1
      have funded:=good B.tag _ B.history ok canon.width 0 (Nat.zero_le _)
      rw [←scaleB] at funded
      exact finiteSource R η [k,scale] (B.history.map Op.words) 0 init rfl funded
    · exact Or.inr (combined ▸ fromRead L ω z _ (combined ▸midOpen) looking)
  have mEmpty:m.cpu.input=[]:=inp2.trans (inp1.trans old.input)
  have mService:m.cpu.mem Reg.service=BitVec.ofNat w svc:=(regsM _ (by decide) (by decide) (by decide)).trans svcWord
  obtain ⟨n,finished,ini,loI,hiI,atD,skip,flag,initD,banks3,regs3,inp3,output3,coin3,reached3,cost3,pfx3⟩:=
    native_fifo_advances_initializer_history core linked scan R cap flush slice k σ last (i+1) w ω v s g.background paired launch.scaleMin m reachedM atM mEmpty
    ((fromZ _ (by decide) (by decide) (by decide)).trans (old.fixed 4 1 (by simp [phaseFixed])))
    ((fromZ _ (by decide) (by decide) (by decide)).trans (old.fixed 5 0 (by simp [phaseFixed])))
    ((fromZ _ (by decide) (by decide) (by decide)).trans (old.fixed 101 slice (by simp [phaseFixed]))) mService
    ((fromZ _ (by decide) (by decide) (by decide)).trans old.clock.2.2.2.1) initRoom initM goodM
  let d':=bankRun L ω m ini
  have hD:bankRun L ω z (credit+work+ini)=d':=by rw [runAdd,combined]
  have lowI (r : ℕ) (lo:2 ≤ r) (normal:r<16 ∨22 ≤ r) (hi:r<128) (free:r∉([24,103,104,105,106,107,108]:List ℕ)):d'.cpu.mem r=m.cpu.mem r:=
    regs3 r lo normal free (Or.inl (show r<sourceMarks R bg by omega))
  have globalLow (r : ℕ) (lo:2 ≤ r) (normal:r<16 ∨22 ≤ r) (hi:r<128) (free:r∉([24,35,102,103,104,105,106,107,108,109]:List ℕ)) : d'.cpu.mem r=z.cpu.mem r:=
    (lowI _ lo normal hi (by simp at free ⊢;omega)).trans (fromZ _ lo hi (by simp at free ⊢;omega))
  have constants (r n : ℕ) (hr:(r,n)∈phaseFixed k cap slice w):d'.cpu.mem r=BitVec.ofNat w n:=by
    obtain ⟨lo,normal,hi,_⟩:=fixedOK _ _ _ _ _ _ hr
    apply (globalLow r lo normal hi _).trans (old.fixed r n hr)
    simp [phaseFixed] at hr;rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>rcases h with ⟨rfl,_⟩ <;>decide
  have nextWorker:h.AtAge R scale (s.age+1) s.frozen logs d':=by
    apply workerFrame R h _ _ _ _ m d' worker2
    · intro r hr;apply lowI <;>simp at hr ⊢ <;>omega
    · intro j hj;exact regs3 _ (by omega) (by omega) (by simp;omega) (Or.inr (workerHigh R bg j))
    · exact banks3 snapshotBank (by change 3≠bg.val;omega)
  have nlive:live≠bg:=ctl.distinct.1
  have liveRegs (j : ℕ) (hj:j<R.length):d'.cpu.mem (sourceMarks R live+j)=z.cpu.mem (sourceMarks R live+j):=by
    have low:128 ≤ sourceMarks R live:=by simp [sourceMarks]
    exact (regs3 _ (by omega) (by omega) (by simp;omega) (sourceRanges R live bg nlive j hj)).trans
      ((regs2 _ (by omega) (by change _≠24;omega) (by change _≠108;omega) (by change _≠102;omega) (Or.inl (sourceLow R live j hj))).trans (regs1 _ (by simp;omega)))
  have rest (b : ℕ) (ne:b≠bg.val) (ns:b≠snapshotBank) (a : ℕ):d'.cells (b,a)=z.cells (b,a):=
    (banks3 b ne a).trans ((banks2 b ns a).trans (congrArg (fun f:(ℕ×ℕ)→₀BitVec w=>f (b,a)) bank1))
  have liveFrame:∀a,d'.cells (live.val,a)=z.cells (live.val,a):=rest _ (fun eq=>nlive (Fin.ext eq)) (by change live.val≠3;omega)
  have liveCoins:seen d'.cpu.coinPos A.tag=seen z.cpu.coinPos A.tag:=(coin3 A.tag (tagDiff k σ i)).trans (congrArg (fun r=>seen r A.tag) (pos2.trans pos1))
  obtain ⟨y,atY,closed,ly⟩:=old.live
  obtain ⟨head,hlen,headReg,tailReg,heap⟩:=old.queue
  have qword (a : ℕ):queueRead d'.cells queueBank a=queueRead z.cells queueBank a:=by
    unfold queueRead;change (⟨d'.cells (4,a),d'.cells (5,a),d'.cells (6,a)⟩:QueueSlot w)=_
    rw [rest 4 (by omega) (by decide),rest 5 (by omega) (by decide),rest 6 (by omega) (by decide)]
  have clockD:NativeClockHeader d' s:=by
    obtain ⟨a,b,c,e,f,g⟩:=old.clock
    exact ⟨(globalLow _ (by decide) (by decide) (by decide) (by decide)).trans a,(globalLow _ (by decide) (by decide) (by decide) (by decide)).trans b,
      (globalLow _ (by decide) (by decide) (by decide) (by decide)).trans c,(globalLow _ (by decide) (by decide) (by decide) (by decide)).trans e,
      (globalLow _ (by decide) (by decide) (by decide) (by decide)).trans f,(globalLow _ (by decide) (by decide) (by decide) (by decide)).trans g⟩
  have len:s.frozen.view.length=s.baseLength:=(logLength k cap σ i _ _ s g ctl).1
  have scaleNow:scale=max s.frozen.view.length (2^k):=by rw [ctl.frozen];exact ctl.baseSize
  have jobCount:snapshotJobs k s.frozen.view=2*scale-s.baseLength:=by
    unfold snapshotJobs;rw [←scaleNow,len]
    have b:s.baseLength ≤ scale:=by rw [←len,scaleNow];exact le_max_left _ _
    dsimp;omega
  have text (positive:0<svc) (j : ℕ) (hj:j<s.frozen.view.length):d'.cells (snapshotBank,(d'.cpu.mem Reg.nextText+BitVec.ofNat w (2*j+2)).toNat)=BitVec.ofNat w (s.frozen.view[j]?.getD 0):=by
    have first:History.first scale ≤ s.age+1:=(native_fifo_half_phase_progress cap flush s launch.scaleMin).1.2.2.mp positive
    have spent:h.spent scale (s.age+1)=h.total:=by simp [History.spent,History.remaining,PhaseSlicing.remaining,first]
    have sem:s.frozen.view=s.frozen.logRev.reverse.foldl (fun x a=>a.apply x) s.frozen.base:=(materialize_phase_edit_log s.frozen.base s.frozen.logRev.reverse).1
    let a:=physical w h.swapped
    have rebuilt:=native_fifo_materialized_snapshot_at_rotation snapshot k w σ w12 h.swapped h.previousScale scale s.frozen.base s.frozen.logRev.reverse [] logs
      launch.scaleMin launch.drift launch.base (by simpa using launch.arrivals) launch.previousFit (fun _=>0) h.origin d' (h.spent scale (s.age+1)) launch.seed launch.frozen (by rw [←sem];exact launch.clear) launch.confined
      (by rw [spent];exact launch.completed) nextWorker.bank (by rw [←sem];exact nextWorker.log)
    have fullText:ScanSlot (workerView d' 0) a.result a.size (s.frozen.view.map TextScan.emit):=by rw [sem];exact rebuilt.1.1
    have res:a.result ≤ 2*2^(w-5):=by cases hs:h.swapped <;>simp [a,physical,hs]
    have lenBound:s.frozen.view.length ≤ maxLen k σ:=by
      have b:s.frozen.view.length ≤ scale:=by rw [scaleNow];exact le_max_left _ _
      omega
    exact native_fifo_service_batch.1 w d' (workerView d' 0) a.result a.size s.frozen.view (fun _=>rfl) nextWorker.pointers.2.1 fullText (by omega) j hj
  have serviceD:d'.cpu.mem Reg.service=BitVec.ofNat w svc:=(lowI _ (by decide) (by decide) (by decide) (by decide)).trans mService
  have result:ServiceBoundary R cap slice k σ last i ω v o d':=by
    refine ⟨?_,inp3,constants,clockD,(globalLow _ (by decide) (by decide) (by decide) (by decide)).trans old.length,
      (lowI _ (by decide) (by decide) (by decide) (by decide)).trans ((regsM _ (by decide) (by decide) (by decide)).trans (newLen.trans old.length)),
      (globalLow _ (by decide) (by decide) (by decide) (by decide)).trans old.openCount,(globalLow _ (by decide) (by decide) (by decide) (by decide)).trans old.frozenCount,
      ⟨h,hs,launch,nextWorker⟩,initD,⟨y,atY,closed,fun i hi=>(liveRegs i hi).trans (ly.1 i hi),fun a=>(liveFrame a).trans (ly.2.1 a),liveCoins.trans ly.2.2⟩,?_,
      (globalLow _ (by decide) (by decide) (by decide) (by decide)).trans old.sweep,?_,?_⟩
    · cases finished with
      | true=>exact Or.inl ⟨atD,flag⟩
      | false=>exact Or.inr ⟨atD,skip rfl⟩
    · refine ⟨head,hlen,constants 4 1 (by simp [phaseFixed]),constants 5 0 (by simp [phaseFixed]),constants 84 2 (by simp [phaseFixed]),constants 85 3 (by simp [phaseFixed]),
        constants 66 1 (by simp [phaseFixed]),constants 67 0 (by simp [phaseFixed]),clockD.2.2.2.1,serviceD,(globalLow _ (by decide) (by decide) (by decide) (by decide)).trans old.cursor,
        ?_,?_,?_,(globalLow _ (by decide) (by decide) (by decide) (by decide)).trans headReg,(globalLow _ (by decide) (by decide) (by decide) (by decide)).trans tailReg,fun x=>(qword x).trans (heap x),?_,text⟩
      · rw [jobCount];exact (globalLow _ (by decide) (by decide) (by decide) (by decide)).trans old.limit
      · rw [←scaleNow];exact clockD.2.2.2.2.2
      · rw [len];exact (globalLow _ (by decide) (by decide) (by decide) (by decide)).trans old.base
      · intro a ha;rcases List.mem_append.mp ha with left|right
        · exact (controllerEdits k cap σ i).2 a left
        · exact (releasedClean o).2 a right
    · have fin:s.roles.retired≠bg:=ctl.distinct.2.1.symm
      exact (congrArg Finset.card (bankKeyEq d' z _ (rest _ (fun eq=>fin (Fin.ext eq)) (by change s.roles.retired.val≠3;omega)))).trans old.retired
    · intro b hb a;exact (rest b (by omega) (by change b≠3;omega) a).trans (old.beyond b hb a)
  exact ⟨credit,work,ini,n,result,hcredit,hw,loI,hiI,cost3,pfx1,(fun j hj=>(pfx2 j hj).2),(fun j hj=>(pfx3 j hj).2),
    noEarly L ω z (credit+work+ini) (hD ▸ (pfx3 ini le_rfl).1),bank1,banks2,h,hs,launch,worker2⟩


private theorem appendState {w : ℕ} (R : Program) (η : ℕ→BitVec w) (start : Option (Config w)) (xs ys : List (List ℕ)) :
    stateFrom R η start (xs++ys)=stateFrom R η (stateFrom R η start xs) ys :=by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (complete R η (feed c x))
private theorem completingRun {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s y : Config w) (done:complete R η s=some y) :
    ∃ n : ℕ,(n:ℕ∞) ≤ time R η s ∧ y=run R η s n:=by
  classical
  by_cases hit:∃ j,IsCompleted R (run R η s j)
  · refine ⟨Nat.find hit,?_,?_⟩
    · unfold time;refine le_iInf fun n=>le_iInf fun h=>?_ ;exact_mod_cast Nat.find_min' hit h
    · unfold complete at done;rw [dif_pos hit] at done;exact (Option.some.inj done).symm
  · simp [complete,hit] at done
private theorem reachedJob {w : ℕ} (R : Program) (η : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (i : ℕ) (feasible:i ≤ ops.length) (y : Config w) (rep:stateAt R η inp ops i=some y) :
    ∃ st,opStart R η inp ops i=some st ∧ ∃ n : ℕ,(n:ℕ∞) ≤ time R η st ∧ y=run R η st n:=by
  cases i with
  | zero=>
    have eq:stateAt R η inp ops 0=complete R η (initConfig w inp):=by
      unfold stateAt;rw [List.take_zero];cases complete R η (initConfig w inp) <;>rfl
    rw [eq] at rep;exact ⟨_,rfl,completingRun _ _ _ _ rep⟩
  | succ i=>
    have bound:i<ops.length:=by omega
    let o:=ops[i]
    have fetch:ops[i]?=some o:=List.getElem?_eq_getElem bound
    have after:stateAt R η inp ops (i+1)=(stateAt R η inp ops i).bind (fun x=>complete R η (feed x o)):=by
      unfold stateAt;rw [List.take_succ_eq_append_getElem bound,appendState]
      have val:= (List.getElem?_eq_some_iff.mp fetch).2;rw [val]
      cases stateFrom R η (complete R η (initConfig w inp)) (ops.take i) with
      | none=>rfl
      | some x=>simp only [Option.bind_some,stateFrom];cases complete R η (feed x o) <;>rfl
    rw [after] at rep
    cases prior:stateAt R η inp ops i with
    | none=>simp [prior] at rep
    | some x=>rw [prior,Option.bind_some] at rep;exact ⟨_,by simp [opStart,prior,fetch],completingRun _ _ _ _ rep⟩


theorem splitBank {w} (c:BankConfig w) (b:ℕ) :
    (bankKeys c b).card+otherBankCells c b=c.cells.support.card:=by
  unfold bankKeys otherBankCells
  rw [Finset.card_image_of_injOn];exact Finset.card_filter_add_card_filter_not _
  intro x hx y hy same
  exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) same

theorem floorOcc {w : ℕ} (u:BankConfig w) (b:Fin 3) (x:Config w) (S:ℝ)
    (data:∀j,u.cells (b.val,j)=x.mem j) (cost:LeReal (usedCells x) S) : (bankKeys u b.val).card≤⌊S⌋₊:=by
  obtain ⟨z,mem,le⟩:=cost
  rw [occupancy u b.val x data] at mem
  have eq:(bankKeys u b.val).card=z:=by exact_mod_cast mem
  exact eq ▸ Nat.le_floor le
theorem budgetPrefix {w} (R:Program) (η:ℕ→BitVec w) (k s:ℕ) (ops pre:List Op) (sub:pre<+:ops) (x:Config w)
    (atX:stateAt R η [k,s] (pre.map Op.words) pre.length=some x) (S:ℝ) (cost:SourceJobCells R η k s ops S) :
    LeReal (usedCells x) S:=by
  obtain ⟨rest,eq⟩:=sub
  have endX:stateAt R η [k,s] (ops.map Op.words) pre.length=some x:=by rw [←eq];simpa [stateAt,List.take_of_length_le (show (pre.map Op.words).length≤pre.length by simp)] using atX
  have fits:pre.length≤ops.length:=by rw [←eq];simp
  obtain ⟨st,hst,n,hn,same⟩:=reachedJob R η [k,s] (ops.map Op.words) pre.length (by simpa using fits) x endX
  exact same ▸ cost pre.length fits _ hst n hn
private theorem stationary {w} (R:Program) (η:ℕ→BitVec w) (x:Config w) (h:IsCompleted R x) (a:ℕ) : run R η x a=x:=by
  induction a with
  | zero=>rfl
  | succ a ih=>
    change (step R η)^[a+1] x=x;rw [Function.iterate_succ_apply'];change step R η (run R η x a)=x;rw [ih]
    obtain ⟨⟨j,h⟩,inp⟩:=h;simp [step,h,inp]
theorem zeroBudget {w} (R:Program) (η:ℕ→BitVec w) (k s:ℕ) (ops:List Op) (n:ℕ) (S:ℝ) (cost:SourceJobCells R η k s ops S) :
    LeReal (usedCells (run R η (initConfig w [k,s]) n)) S:=by
  classical
  let st:=initConfig w [k,s]
  by_cases lo:(n:ℕ∞)≤time R η st
  · exact cost 0 (Nat.zero_le _) st rfl n lo
  · have existsN:∃j,IsCompleted R (run R η st j):=by
      by_contra! nope;simp [time,nope] at lo
    let j:=Nat.find existsN
    have read:IsCompleted R (run R η st j):=Nat.find_spec existsN
    have jl:(j:ℕ∞)≤time R η st:=by unfold time;refine le_iInf fun n=>le_iInf fun done=>?_;exact_mod_cast Nat.find_min' existsN done
    have jn:j≤n:=by by_contra! gt;apply lo;exact (show (n:ℕ∞)≤j by exact_mod_cast gt.le).trans jl
    have same:run R η st n=run R η st j:=by
      change (step R η)^[n] st=_
      rw [show n=(n-j)+j by omega,Function.iterate_add_apply]
      exact stationary R η _ read _
    exact same ▸ cost 0 (Nat.zero_le _) st rfl j jl


end NativeChargeProof
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas NativeChargeProof
set_option maxHeartbeats 1500000
theorem cutProjection (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ)
    (last i:ℕ) (o:Op) (got:σ[i]?=some o) {w:ℕ} (ω v:ℕ→BitVec w) (st z c:BankConfig w)
    (before:ℕ) (S T:ℝ) (seen:ℕ→ℕ→ℕ) :
    let op:=i+1;let L:=program R cap slice;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let p:=onlineReplay k cap σ i;let g:=p.2;let s:=p.1;let t:=prefixSize k σ B.start;let a:=prefixSize k σ A.start
    let r:=retiredCells L ω k σ B.start;let old:=r-sweptSlots r (phaseLength s.baseSize) s.age
    let slots:=3*(s.queue.edits.length+1)
    bankStart L ω [k] (σ.map Op.words) op=some st → bankRun L ω st before=c →
    LivePhase R cap slice k σ last i ω v o s g A B seen z →
    (∀b≠snapshotBank,∀j,c.cells (b,j)=z.cells (b,j)) →
    SourceJobCells R (laneWords A.tag v) k a A.history S → SourceJobCells R (laneWords B.tag v) k t B.history T →
    otherBankCells c snapshotBank≤⌊S⌋₊+⌊T⌋₊+old+slots ∧
    otherBankCells c s.roles.background.val≤⌊S⌋₊+old+slots+(bankKeys c snapshotBank).card := by
  intro op L A B p g s t a r old slots start reached phase bystanders cellA cellB
  have ctl:=online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp got).choose.le
  obtain ⟨ab,br,ra⟩:=ctl.1.distinct
  have scale:s.baseSize=t:=ctl.1.baseSize
  obtain ⟨history,rest,eq⟩:=ctl.2 o got
  have prior:g.background<+:B.history:=⟨_,by rw [←eq,List.append_assoc]⟩
  have live:g.live++[o]=A.history:=history
  obtain ⟨x,priorX,_,dataX⟩:=phase.live
  have budgetA:(bankKeys z s.roles.live.val).card≤⌊S⌋₊:=
    floorOcc z _ x S dataX.2.1 (budgetPrefix R _ k a A.history (g.live++[o]) ⟨[],by simpa using live⟩ x priorX S cellA)
  have budgetB:(bankKeys z s.roles.background.val).card≤⌊T⌋₊:=by
    rcases phase.init with ⟨_,_,_,_,data,_⟩|⟨_,_,_,_,_,y,src,_,data⟩
    · exact floorOcc z _ _ T data.2.1 (scale ▸ zeroBudget R _ k t B.history _ T cellB)
    · exact floorOcc z _ y T data.2.1 (budgetPrefix R _ k t B.history g.background prior y (scale ▸ src) T cellB)
  have keys (b:Fin 3):bankKeys c b.val=bankKeys z b.val:=bankKeyEq _ _ _ (bystanders _ (by change b.val≠3;omega))
  have oldC:(bankKeys c s.roles.retired.val).card=old:=(congrArg Finset.card (keys _)).trans phase.retired
  obtain ⟨q,_,_,_,qrep⟩:=phase.queue
  let pending:=(s.queue.edits++releasedEdit (some o)).map (ServiceBatch.slot w)
  have queue : ∀j,queueRead c.cells 4 j=if q≤j then (pending[j-q]?).getD default else default:=by
    intro j
    have same:queueRead c.cells 4 j=queueRead z.cells 4 j:=by simp only [queueRead,bystanders 4 (by decide),bystanders (4+1) (by decide),bystanders (4+2) (by decide)]
    exact same.trans (qrep j)
  have part:=(native_fifo_seven_bank_accounting R cap slice w ω [k] (σ.map Op.words) op st start before).2.2
  rw [reached] at part
  have bound:=part s.roles ab (Ne.symm ra) br q pending queue
  have lens:pending.length ≤ s.queue.edits.length+1:=by
    have small:(releasedEdit (some o)).length≤1:=by cases o <;>simp [releasedEdit]
    simp [pending];omega
  have bh:=splitBank c s.roles.background.val;have sh:=splitBank c snapshotBank
  rw [oldC,keys s.roles.live] at bound
  rw [keys s.roles.background] at bound bh
  dsimp only [slots];omega
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas NativeChargeProof
set_option maxHeartbeats 2000000
private theorem logGrowth (k cap:ℕ) (σ:List Op) (i:ℕ) :
    (onlineReplay k cap σ i).1.logRev.length≤(onlineReplay k cap σ i).1.age := by
  let good:=fun (v:ReplayController×ReplayGhost)=>v.1.logRev.length≤v.1.age
  have move (v:ReplayController×ReplayGhost) (h:good v) (o:Op):good (replayTransition k cap v o):=by
    have le:(releasedEdit (some o)).length≤1:=by cases o <;>simp [releasedEdit]
    change v.1.logRev.length≤v.1.age at h
    change (v.1.advance k cap o).logRev.length≤(v.1.advance k cap o).age
    unfold ReplayController.advance;split <;>simp <;>omega
  have all (xs:List Op) (v:ReplayController×ReplayGhost) (h:good v):good (xs.foldl (replayTransition k cap) v):=by
    induction xs generalizing v with
    | nil=>exact h
    | cons o os ih=>exact ih _ (move _ h _)
  exact all (σ.take i) (replayInitial k) le_rfl

theorem solution (cst:ℝ) (e cap:ℕ) (_hc:1<cst) (flush:Flushes cap)
    (linked:LinkedProgramSpec) (scan:OracleScanSpec) (core:StreamingJobStepSpec) (ingress:ReplayIngressSpec)
    (frozen:FrozenSnapshotSpec) : PhaseKernels cst e cap @ChargedToService := by
  classical
  intro K d R pos limit
  let slice:=initialSteps K
  refine ⟨max (64+cap+slice) (2*d),?_⟩
  intro k hk σ valid w fit last bound ω v paired
  have wide:(64+cap+slice)*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_max_left _ _)).trans fit
  have safe:2*d*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_max_right _ _)).trans fit
  let L:=program R cap slice
  have coroutine:=banked_source_coroutine (banked_source_instruction_step banked_source_data_correct).1
  have jobs:=(bank_streaming_source_job coroutine).2
  intro i eq prev reached boundary o got terminal
  subst last
  intro st A B a t ctl r old α β I U Q S T qnon times qbound cellsA cellsB
  let op:=i+1
  have gotW:(σ.map Op.words)[i]?=some o.words:=by simp [List.getElem?_map,got]
  change bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i)=some prev at reached
  have atSt:bankStart L ω [k] (σ.map Op.words) op=some st:=by simp [bankStart,op,reached,gotW,st]
  have ctrl:=online_fifo_controller k cap σ (flush k hk σ valid) i (by omega)
  have scale:ctl.baseSize=t:=ctrl.1.baseSize
  let past:=(onlineReplay k cap σ i).2.live
  obtain ⟨live,phase,openLive,x,y,N,atX,atY,exactN,spent,mem⟩:=
    liveFromBoundary cst e cap flush linked scan core jobs ingress K slice k d R σ hk valid op i w (by omega) bound wide safe ω v paired prev o got reached boundary (Or.inl terminal)
  let z:=bankRun L ω st live
  have history:past++[o]=A.history:=(ctrl.2 o got).1
  have len:A.history.length=past.length+1:=by rw [←history,List.length_append];rfl
  have item:A.history[past.length]?=some o:=by rw [←history];simp
  let src:=feed x o.words
  have atSrc:opStart R α [k,a] (A.history.map Op.words) A.history.length=some src:=by
    rw [←history];simpa [src] using lastSource R α [k,a] (past.map Op.words) o.words x (by simpa using atX)
  have timeS:LeReal (time R α src) (U+Q):=by
    have common:LeReal (opTime R α [k,a] (A.history.map Op.words) A.history.length) (U+Q):=by
      cases o with
      | qry κ pat=> exact qbound κ pat rfl
      | ins j v | del j=>
        rw [len]
        obtain ⟨m,hm,hu⟩:=times.2 _ _ item rfl
        exact ⟨m,hm,by linarith⟩
    simpa [opTime,atSrc] using common
  obtain ⟨mTime,hTime,price⟩:=timeS
  have nFit:N≤⌊U+Q⌋₊:=by
    have same:N=mTime:=by exact_mod_cast exactN.trans hTime
    exact same ▸ Nat.le_floor price
  obtain ⟨credit,work,ini,n,mid,grant,steps,_,iniTime,funded,hc,hw,hi,openMid,eqCell,frame,h,hs,hlaunch,hnew⟩:=
    serviceFromLive cst e cap flush linked scan core coroutine frozen slice k d R σ hk valid op i w (by omega) bound wide safe ω v paired z o got phase (Or.inl terminal)
  let l:=bankRun L ω z credit;let m:=bankRun L ω l work
  have zpath:bankRun L ω st live=z:=rfl
  have lpath:bankRun L ω st (live+credit)=l:=runAdd L ω st live credit
  have mpath:bankRun L ω st (live+credit+work)=m:=by rw [runAdd,lpath]
  have epath:bankRun L ω st (live+credit+work+ini)=bankRun L ω m ini:=by rw [runAdd,mpath]
  have closed:∀j≤live+credit+work+ini,¬BankCompleted L (bankRun L ω st j):=by
    apply noEarly
    have last:=openMid (credit+work+ini) le_rfl
    rwa [epath,show bankRun L ω m ini=bankRun L ω z (credit+work+ini) by simp only [m,l,runAdd]] 
  have iniBound:LeReal (time R β (initConfig w [k,t])) (K*t) → ini≤(slice+1)*(R.length+48):=by
    intro pay
    have fake:SourceJobTimes R β k ctl.baseSize [] (K*ctl.baseSize) 0:=by
      rw [scale]
      exact ⟨pay,by simp⟩
    have sz:2≤ctl.baseSize:=by rw [scale];have :=Nat.pow_le_pow_right (by decide : 0<2) hk;change 2 ≤ max (textAt σ B.start).length (2^k); exact le_trans (by simpa using this) (le_max_right ..)
    obtain ⟨N,limit,done,_⟩:=(native_fifo_half_phase_progress cap flush ctl sz).2.2 R K k w β [] 0 fake
    exact iniTime.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (funded N done limit)))
  have ht:work≤300*(131072*(1+Nat.clog 2 t)+2):=by rw [←scale]; exact steps
  refine ⟨live,credit,work,ini,?_,spent.trans (by gcongr),grant,ht,iniBound,?_⟩
  · exact epath ▸ mid
  intro j hj
  refine ⟨closed j hj,?_⟩
  let size:=nAt k σ op
  let slots:=3*(ctl.queue.edits.length+1)
  have lg:ctl.logRev.length≤ctl.age:=logGrowth k cap σ i
  have addL:(releasedEdit (some o)).length≤1:=by cases o <;>simp [releasedEdit]
  have logs:(ctl.logRev.reverse++releasedEdit (some o)).length≤ctl.age+1:=by simp;omega
  have retired:(bankKeys st ctl.roles.retired.val).card=old:=by
    change (bankKeys prev ctl.roles.retired.val).card=_
    dsimp only [old];rw [←scale];exact boundary.2.2.2.2.2.2.2.2.1
  obtain ⟨h0,_,launch0,img0⟩:=boundary.2.2.1
  have initialBudget:=(native_fifo_linear_snapshot_footprint cap k flush hk σ valid i (by omega) R h0 prev _ launch0 ctl.age img0 (by change ctl.logRev.reverse.length≤ctl.age+1;rw [List.length_reverse];omega)).1
  change (bankKeys st snapshotBank).card+slots+16≤600*(1+size) at initialBudget
  have initOthers:=(native_fifo_boundary_bank_budgets R cap slice k flush hk σ valid op i o got ω v prev S T boundary.1 atSt cellsA cellsB).2.2.1
  change otherBankCells st ctl.roles.live.val≤⌊T⌋₊+(bankKeys st ctl.roles.retired.val).card+(bankKeys st snapshotBank).card+3*ctl.queue.edits.length at initOthers
  rw [retired] at initOthers
  have liveAll (u:ℕ) (hu:u≤live):(bankRun L ω st u).cells.support.card≤610*(1+size)+⌊S⌋₊+⌊T⌋₊+old:=by
    obtain ⟨v_,vle,cell⟩:=mem u hu
    have within:(v_:ℕ∞)≤time R α src:=exactN ▸ (by exact_mod_cast vle : (v_:ℕ∞)≤N)
    obtain ⟨z_,h_,le⟩:=cellsA _ le_rfl _ atSrc v_ within
    change ((bankRun L ω st u).cells.support.card:ℕ∞)≤(otherBankCells st ctl.roles.live.val:ℕ∞)+usedCells (run R α src v_)+15 at cell
    rw [h_] at cell
    have cell':(bankRun L ω st u).cells.support.card≤otherBankCells st ctl.roles.live.val+z_+15:=by exact_mod_cast cell
    have small:=Nat.le_floor le
    unfold slots at initialBudget;omega
  have boundZ:z.cells.support.card≤610*(1+size)+⌊S⌋₊+⌊T⌋₊+old:=liveAll _ le_rfl
  have atL (b:ℕ) (_:b≠snapshotBank) (x:ℕ):l.cells (b,x)=z.cells (b,x):=by rw [show l.cells=z.cells from eqCell]
  have atM (b:ℕ) (hb:b≠snapshotBank) (x:ℕ):m.cells (b,x)=z.cells (b,x):=(frame b hb x).trans (atL b hb x)
  obtain ⟨othersL,_⟩:=cutProjection R cap slice k flush hk σ valid op i o got ω v st z l (live+credit) S T _ atSt lpath phase atL cellsA cellsB
  obtain ⟨_,othersM⟩:=cutProjection R cap slice k flush hk σ valid op i o got ω v st z m (live+credit+work) S T _ atSt mpath phase atM cellsA cellsB
  let oldC:=r-sweptSlots r (phaseLength ctl.baseSize) ctl.age
  have sameOld:oldC=old:=by dsimp only [oldC,old];rw [scale]
  change otherBankCells l snapshotBank≤⌊S⌋₊+⌊T⌋₊+oldC+slots at othersL
  change otherBankCells m ctl.roles.background.val≤⌊S⌋₊+oldC+slots+(bankKeys m snapshotBank).card at othersM
  rw [sameOld] at othersL othersM
  obtain ⟨snap,peak⟩:=native_fifo_linear_snapshot_footprint cap k flush hk σ valid i (by omega) R h m _ hlaunch (ctl.age+1) hnew logs
  change (bankKeys m snapshotBank).card+slots+16≤600*(1+size) at snap
  let charge:=147+4*ctl.frozen.base.length+7*ctl.frozen.logRev.length+45*(2^Nat.clog 2 ctl.frozen.logRev.length)+7*(ctl.logRev.reverse++releasedEdit (some o)).length+1
  change charge+slots+16≤600*(1+size) at peak
  have workAll (u:ℕ) (hu:u≤work):(bankRun L ω l u).cells.support.card≤610*(1+size)+⌊S⌋₊+⌊T⌋₊+old:=by
    have step:=hw u hu
    change ((bankRun L ω l u).cells.support.card:ℕ∞)≤(otherBankCells l snapshotBank:ℕ∞)+(charge:ℕ) at step
    have small:(bankRun L ω l u).cells.support.card≤otherBankCells l snapshotBank+charge:=by exact_mod_cast step
    omega
  by_cases a0:j≤live
  · exact liveAll j a0
  by_cases a1:j≤live+credit
  · obtain ⟨u,ju⟩:=Nat.exists_eq_add_of_le (by omega : live≤j)
    rw [ju,runAdd,zpath]
    exact (hc u (by omega)).trans boundZ
  by_cases a2:j≤live+credit+work
  · obtain ⟨u,ju⟩:=Nat.exists_eq_add_of_le (by omega : live+credit≤j)
    rw [ju,runAdd,lpath];exact workAll u (by omega)
  obtain ⟨u,ju⟩:=Nat.exists_eq_add_of_le (by omega : live+credit+work≤j)
  rw [ju,runAdd,mpath]
  rcases hi u (by omega) with bound|⟨b,_,hmem⟩
  · exact bound.trans (workAll _ le_rfl)
  · obtain ⟨v_,hv,hle⟩:=zeroBudget R β k t B.history (ctl.age*slice+b) T cellsB
    change ((bankRun L ω m u).cells.support.card:ℕ∞)≤(otherBankCells m ctl.roles.background.val:ℕ∞)+usedCells (run R β (initConfig w [k,ctl.baseSize]) (ctl.age*slice+b))+1 at hmem
    rw [scale,hv] at hmem
    have small:(bankRun L ω m u).cells.support.card≤otherBankCells m ctl.roles.background.val+v_+1:=by exact_mod_cast hmem
    have limit:=Nat.le_floor hle
    change (bankRun L ω m u).cells.support.card≤610*(1+size)+⌊S⌋₊+⌊T⌋₊+old
    omega

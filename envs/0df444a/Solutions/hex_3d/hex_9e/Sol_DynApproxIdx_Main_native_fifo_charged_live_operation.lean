-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_charged_live_operation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:14:06.368277+00:00
-- url     : https://prove2.me/submissions/1abe6d61-532b-4107-8576-51e00de2bab7

import Theorems.hex_4e.hex_7a.Thm_DynApproxIdx_Main_native_fifo_completed_live_interval
import Theorems.hex_ca.hex_0e.Thm_DynApproxIdx_Main_native_fifo_stages_arrival
import Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option maxHeartbeats 1500000
private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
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
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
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


private theorem lastSource {w : ℕ} (R : Program) (η : ℕ→BitVec w) (input : List ℕ) (ops : List (List ℕ))
    (x : List ℕ) (c : Config w) (hc:stateAt R η input ops ops.length=some c) : opStart R η input (ops++[x]) (ops.length+1)=some (feed c x) :=by
  have past:stateAt R η input (ops++[x]) ops.length=some c:=by simpa [stateAt] using hc
  simp [opStart,past]

private theorem maxBounds (xs : List ℕ) (init : ℕ) (b : ℕ) : xs.foldl max init ≤ b ↔ init ≤ b ∧ ∀ x∈xs,x ≤ b :=by
  induction xs generalizing init with
  | nil=>simp
  | cons a xs ih=>simp [ih,and_assoc]
private theorem querySize (k : ℕ) (σ : List Op) (w i : ℕ) (κ : QKind) (pat : List ℕ)
    (fit:4*widthReq k σ ≤ w) (used:σ[i]?=some (.qry κ pat)) : 6 < 2^(w-1) ∧ pat.length+1 < 2^(w-1) :=by
  have usedOp:.qry κ pat∈σ:=List.mem_of_getElem? used
  have member:pat.length∈σ.flatMap Op.words:=List.mem_flatMap.mpr ⟨.qry κ pat,usedOp,by simp [Op.words]⟩
  have limit:pat.length ≤ maxWord σ:=(maxBounds _ 0 (maxWord σ)).1 le_rfl |>.2 _ member
  let m:=maxLen k σ+maxWord σ+3;let width:=widthReq k σ
  have maxWordFits:m ≤ 2^width:=Nat.le_pow_clog (by decide : 1 < 2) m
  have three:3 ≤ m:=by dsimp [m];omega
  have minWidth:2 ≤ width:=by
    by_contra hf;interval_cases width <;>norm_num at maxWordFits <;>omega
  change 4*width ≤ w at fit
  have monotone:2^width ≤ 2^(w-1):=Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have eight:(8:ℕ) ≤ 2^(w-1):=by change 2^3 ≤ 2^(w-1);exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor <;> dsimp only [m] at maxWordFits <;>omega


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

theorem solution (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec) (jobs : StreamingJobRunSpec)
    (ingress : ReplayIngressSpec) (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ)
    (last i:ℕ) (o:Op) (atOp:σ[i]?=some o) (b:Fin 3) {w:ℕ} (width:4*widthReq k σ≤w) (ω v:ℕ→BitVec w)
    (c:BankConfig w) (x:Config w) (n base count tail:ℕ) (U Q S I:ℝ) (qnon:0≤Q) :
    let op:=i+1;let L:=program R cap slice;let loc:=address R cap slice;let A:=liveScript k σ op;let size:=prefixSize k σ A.start
    let past:=(onlineReplay k cap σ i).2.live;let η:=laneWords A.tag v;let init:=initialCursor w k
    let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) init v r).seen
    let reach:=fun (d:BankConfig w)=>∃r,(hostTick L (σ.map Op.words) last ω)^[r] init=⟨op,d⟩
    DemandMatches (demand R cap slice k σ last w) ω v → reach c → stateAt R η [k,size] (past.map Op.words) past.length=some x →
    LaneBank R b seen A.tag c x → SourceJobTimes R η k size A.history I U → SourceJobCells R η k size A.history S →
    (∀ κ pat,o=.qry κ pat → LeReal (opTime R η [k,size] (A.history.map Op.words) A.history.length) (U+Q)) →
    c.cpu.pc=loc .waitInput → c.cpu.input=o.words → c.cpu.mem 3=BitVec.ofNat w n →
    c.cpu.mem Reg.live=BitVec.ofNat w b.val → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
    c.cpu.mem Reg.two=BitVec.ofNat w 2 → c.cpu.mem Reg.three=BitVec.ofNat w 3 → c.cpu.mem Reg.seven=BitVec.ofNat w 7 →
    c.cpu.mem Reg.openLog=BitVec.ofNat w base → c.cpu.mem Reg.openCount=BitVec.ofNat w count →
    c.cpu.mem Reg.tail=BitVec.ofNat w tail → c.cpu.mem (Reg.queueBase+2)=1 →
    base+7*count+7<2^w → tail+1<2^w → (∀ j a,o=.ins j a → j≤n) → (∀j,o=.del j → j<n) →
    ∃ t y,let d:=bankRun L ω c t
      d.cpu.pc=loc .liveDone ∧ d.cpu.input=[] ∧ reach d ∧ complete R η (feed x o.words)=some y ∧
      IsCompleted R y ∧ LaneBank R b seen A.tag d y ∧ d.cpu.output=c.cpu.output++y.output.drop x.output.length ∧
      (∀ j≠A.tag,seen d.cpu.coinPos j=seen c.cpu.coinPos j) ∧ (∀ j≤t,¬BankCompleted L (bankRun L ω c j)) ∧
      t≤54+(⌊U+Q⌋₊+1)*(R.length+25) ∧
      ∀ j≤t,(bankRun L ω c j).cells.support.card≤otherBankCells c b.val+⌊S⌋₊+15 := by
  classical
  intro op L loc A size past η init seen reach paired reached atX lane times cells qbudget pc input length role one zero two three seven log countAt tailAt queueOne fit tailFit ins del
  let st:=feed x o.words
  have timeline:=online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp atOp).choose.le
  have hist:past++[o]=A.history:=(timeline.2 o atOp).1
  have len:A.history.length=past.length+1:=by rw [←hist,List.length_append];rfl
  have item:A.history[past.length]?=some o:=by rw [←hist];simp
  have start:opStart R η [k,size] (A.history.map Op.words) A.history.length=some st:=by
    rw [←hist];simpa [st] using lastSource R η [k,size] (past.map Op.words) o.words x (by simpa using atX)
  have bounded:LeReal (time R η st) (U+Q):=by
    have common:LeReal (opTime R η [k,size] (A.history.map Op.words) A.history.length) (U+Q):=by
      cases o with
      | qry κ pat=>exact qbudget κ pat rfl
      | ins j a | del j=>
        rw [len]
        obtain ⟨m,hm,hu⟩:=times.2 _ _ item rfl
        exact ⟨m,hm,by linarith⟩
    simpa [opTime,start] using common
  obtain ⟨m,clock,price⟩:=bounded
  have finite:∃y,complete R η st=some y:=by
    by_cases h:∃n,IsCompleted R (run R η st n)
    · exact ⟨_,dif_pos h⟩
    · have dead:∀j,¬IsCompleted R (run R η st j):=fun j h'=>h ⟨j,h'⟩
      simp [time,dead] at clock
  have space (j:ℕ) (hj:(j:ℕ∞)≤time R η st):usedCells (run R η st j)≤(⌊S⌋₊:ℕ):=by
    obtain ⟨z,h,hz⟩:=cells _ le_rfl _ start _ hj;rw [h];exact_mod_cast Nat.le_floor hz
  have startSpace:=cells _ le_rfl _ start 0 (by simp)
  obtain ⟨M,mem0,limit0⟩:=startSpace
  change usedCells st=(M:ℕ∞) at mem0
  have Mbound:M≤⌊S⌋₊:=Nat.le_floor limit0
  let raw:List ℕ:=match o with | .qry _ p=>p | _=>[]
  have wideRaw:6<2^(w-1) ∧ raw.length+1<2^(w-1):=by
    cases o with
    | qry κ pat=>exact querySize k σ w i κ pat width atOp
    | ins j a | del j=>
      have roof:=Nat.le_pow_clog (by decide : 1<2) (maxLen k σ+maxWord σ+3)
      change _≤2^(widthReq k σ) at roof
      have low:2≤widthReq k σ:=by by_contra! h;interval_cases z:widthReq k σ <;> simp_all
      have high:2^3≤2^(w-1):=Nat.pow_le_pow_right (by decide) (by omega)
      constructor
      · omega
      · change 0+1<2^(w-1);omega
  have link:∀l j,j<(block R cap slice loc l).length → L[loc l+j]?=(block R cap slice loc l)[j]?:=(linked R cap slice).2
  obtain ⟨a,ma,parsed,ln,fr,io,_⟩:=ingress.1 L (loc .waitInput) (loc .edit) (loc .query) (link .waitInput) w ω c n o pc input length one zero wideRaw.1 del
  let u:=bankRun L ω c a
  have frame (r:ℕ) (h:r≠3) (hr:r<16 ∨ 19<r):u.cpu.mem r=c.cpu.mem r:=fr r h hr
  obtain ⟨c1,out1,pos1⟩:=io a le_rfl
  have raw1:u.cpu.input=raw:=by cases o <;> exact parsed.2.1
  obtain ⟨btime,mb,runPC,cb,ib,ob,pb,words,_,_,fr2,open2,peak2⟩:=
    native_fifo_stages_arrival linked R cap slice w ω u o n base count tail parsed ln
      ((frame _ (by decide) (by decide)).trans one) ((frame _ (by decide) (by decide)).trans zero)
      ((frame _ (by decide) (by decide)).trans two) ((frame _ (by decide) (by decide)).trans three)
      ((frame _ (by decide) (by decide)).trans seven) ((frame _ (by decide) (by decide)).trans log)
      ((frame _ (by decide) (by decide)).trans countAt) ((frame _ (by decide) (by decide)).trans tailAt)
      ((frame _ (by decide) (by decide)).trans queueOne) (by omega) fit tailFit ins del
  let z:=bankRun L ω u btime
  have combined:bankRun L ω c (a+btime)=z:=runAdd L ω c a btime
  have zopen:¬BankCompleted L z:=open2 _ le_rfl
  have rz:reach z:=by
    obtain ⟨r,rr⟩:=reached
    refine ⟨(a+btime)+r,?_⟩;rw [Function.iterate_add_apply,rr,hostUntil L ω (σ.map Op.words) last op c (a+btime) (fun j hj=>noEarly L ω c (a+btime) (combined ▸ zopen) j hj.le),combined]
  obtain ⟨marks,data,cnt⟩:=lane
  have bankZ (r:ℕ):z.cells (b.val,r)=st.mem r:=by
    change z.cells=_ at cb
    rw [cb];cases o <;> dsimp only <;> first | rw [fifoFrame,snapshotWrites,c1];exact data r | rw [snapshotWrites,c1];exact data r
  have high:128 ≤ sourceMarks R b:=by simp [sourceMarks]
  have zmarks:SourcePCMarks z (sourceMarks R b) R.length st.pc:=by
    intro j hj
    exact (fr2 _ (by simp [Reg.tmp,Reg.ptr,Reg.rawLeft,Reg.headerLeft,Reg.openCount,Reg.tail,Reg.queueBase];omega)).trans ((frame _ (by omega) (by omega)).trans (marks j hj))
  have pz:z.cpu.coinPos=c.cpu.coinPos:=pb.trans pos1
  obtain ⟨l,y,lp,lemp,virtual,closed,wrote,ym,yb,_,_,yc,others,unblocked,_,reachedY,N,_,exactTime,spent,memory⟩:=
    native_fifo_completed_live_interval linked scan oneStep jobs R cap slice k σ last op b ω v paired z st _ rz wideRaw.1 runPC
      (by change z.cpu.input=u.cpu.input at ib;rw [ib,raw1];exact wideRaw.2)
      ((fr2 _ (by decide)).trans ((frame _ (by decide) (by decide)).trans role))
      ((fr2 _ (by decide)).trans ((frame _ (by decide) (by decide)).trans one))
      ((fr2 _ (by decide)).trans ((frame _ (by decide) (by decide)).trans zero))
      zmarks (words x) bankZ (pz ▸ cnt) (Or.inl finite)
  have endEq:bankRun L ω c (a+btime+l)=bankRun L ω z l:=by rw [runAdd,combined]
  have origEq:=currentSpace b.val c c st data (fun _ _ _=>rfl)
  have zEq:=currentSpace b.val z z st bankZ (fun _ _ _=>rfl)
  rw [mem0,←Nat.cast_add] at origEq zEq
  have orig:c.cells.support.card=otherBankCells c b.val+M:=by exact_mod_cast origEq
  have zc:z.cells.support.card=otherBankCells z b.val+M:=by exact_mod_cast zEq
  have headBound:=peak2 btime le_rfl
  change z.cells.support.card≤u.cells.support.card+10 at headBound
  change u.cells=c.cells at c1;rw [c1] at headBound
  have zother:otherBankCells z b.val≤otherBankCells c b.val+10:=by omega
  have nBound:N≤⌊U+Q⌋₊:=by
    have hm:N=m:=by exact_mod_cast exactTime.trans clock
    exact hm ▸ Nat.le_floor price
  refine ⟨a+btime+l,y,?_⟩;dsimp only;rw [endEq]
  refine ⟨lp,lemp,reachedY,virtual,closed,⟨ym,yb,yc⟩,?_,?_,noEarly L ω c _ (endEq ▸ unblocked l le_rfl),?_,?_⟩
  · rw [wrote];exact congrArg (fun arr=>arr++y.output.drop x.output.length) (ob.trans out1)
  · intro j hj;exact (others j hj).trans (congrArg (fun t=>seen t j) pz)
  · have mul:=Nat.mul_le_mul_right (R.length+25) (Nat.add_le_add_right nBound 1);omega
  · intro j hj
    by_cases left:j≤a
    · rw [(io j left).1];omega
    by_cases mid:j≤a+btime
    · have h:=peak2 (j-a) (by omega)
      change _≤u.cells.support.card+10 at h;rw [c1] at h
      rw [show j=a+(j-a) by omega,runAdd];exact h.trans (by omega)
    · have offset:j=a+btime+(j-(a+btime)):=by omega
      obtain ⟨q,hq,small⟩:=memory (j-(a+btime)) (by omega)
      have bound:=space q (by rw [←exactTime];exact_mod_cast hq)
      have hh:=small.trans (add_le_add (add_le_add (le_refl _) bound) le_rfl)
      have ss:(bankRun L ω z (j-(a+btime))).cells.support.card≤otherBankCells z b.val+⌊S⌋₊+5:=by exact_mod_cast hh
      rw [offset,runAdd,combined];omega

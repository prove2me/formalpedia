-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_service_boundary_footprint
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:30:21.055705+00:00
-- url     : https://prove2.me/submissions/e7014627-114b-4456-83c0-4c3b4f3ac8fc

import Definitions.hex_a5.hex_ed.Def_DynApproxIdx_Main_NativeOperationServiceBoundary
import Theorems.hex_58.hex_16.Thm_DynApproxIdx_Main_native_fifo_completed_service_interval
import Theorems.hex_62.hex_fb.Thm_DynApproxIdx_Main_native_fifo_linear_snapshot_footprint
import Theorems.hex_c6.hex_6e.Thm_DynApproxIdx_Main_native_fifo_seven_bank_accounting
import Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas
set_option maxHeartbeats 1500000
private theorem key {w b i : ℕ} (u : BankConfig w) : i∈bankKeys u b ↔ u.cells (b,i)≠0:=by
  unfold bankKeys;simp [Finset.mem_image,Prod.exists,Finsupp.mem_support_iff]
private theorem occupancy {w : ℕ} (u : BankConfig w) (b : ℕ) (x : Config w) (data : ∀ i,u.cells (b,i)=x.mem i) :
    usedCells x=((bankKeys u b).card:ℕ∞):=by
  let keys:=bankKeys u b
  have same:{i:ℕ | x.mem i≠0}=(keys:Set ℕ):=by
    ext i;change (x.mem i≠0) ↔ i∈bankKeys u b;rw [key,data]
  unfold usedCells;rw [same,Set.encard_coe_eq_coe_finsetCard]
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


private theorem floorOcc {w : ℕ} (u:BankConfig w) (b:Fin 3) (x:Config w) (S:ℝ)
    (data:∀j,u.cells (b.val,j)=x.mem j) (cost:LeReal (usedCells x) S) : (bankKeys u b.val).card≤⌊S⌋₊:=by
  obtain ⟨z,mem,le⟩:=cost
  rw [occupancy u b.val x data] at mem
  have eq:(bankKeys u b.val).card=z:=by exact_mod_cast mem
  exact eq ▸ Nat.le_floor le
private theorem budgetPrefix {w} (R:Program) (η:ℕ→BitVec w) (k s:ℕ) (ops pre:List Op) (sub:pre<+:ops) (x:Config w)
    (atX:stateAt R η [k,s] (pre.map Op.words) pre.length=some x) (S:ℝ) (cost:SourceJobCells R η k s ops S) :
    LeReal (usedCells x) S:=by
  obtain ⟨rest,eq⟩:=sub
  have endX:stateAt R η [k,s] (ops.map Op.words) pre.length=some x:=by rw [←eq];simpa [stateAt,List.take_of_length_le (show (pre.map Op.words).length≤pre.length by simp)] using atX
  have fits:pre.length≤ops.length:=by rw [←eq];simp
  obtain ⟨st,hst,n,hn,same⟩:=reachedJob R η [k,s] (ops.map Op.words) pre.length (by simpa using fits) x endX
  exact same ▸ cost pre.length fits _ hst n hn
private theorem queueGrowth (k cap:ℕ) (σ:List Op) (i:ℕ) :
    let p:=(onlineReplay k cap σ i).1
    p.queue.edits.length≤p.age ∧ p.logRev.length≤p.age :=by
  let good:=fun (v:ReplayController×ReplayGhost)=>v.1.queue.edits.length≤v.1.age ∧ v.1.logRev.length≤v.1.age
  have step (v:ReplayController×ReplayGhost) (hv:good v) (o:Op):good (replayTransition k cap v o):=by
    obtain ⟨q,h⟩:=hv
    have ln:(releasedEdit (some o)).length≤1:=by cases o <;> simp [releasedEdit]
    change (v.1.advance k cap o).queue.edits.length≤(v.1.advance k cap o).age ∧ (v.1.advance k cap o).logRev.length≤(v.1.advance k cap o).age
    unfold ReplayController.advance;split
    · simp
    · simp only [DeferredQueue.next,List.length_drop,List.length_append];omega
  have all (xs:List Op) (v:ReplayController×ReplayGhost) (hv:good v):good (xs.foldl (replayTransition k cap) v):=by
    induction xs generalizing v with
    | nil=>exact hv
    | cons o os ih=>exact ih _ (step v hv o)
  exact all (σ.take i) (replayInitial k) ⟨le_rfl,le_rfl⟩
private theorem stationary {w} (R:Program) (η:ℕ→BitVec w) (x:Config w) (h:IsCompleted R x) (a:ℕ) : run R η x a=x:=by
  induction a with
  | zero=>rfl
  | succ a ih=>
    change (step R η)^[a+1] x=x;rw [Function.iterate_succ_apply'];change step R η (run R η x a)=x;rw [ih]
    obtain ⟨⟨j,h⟩,inp⟩:=h;simp [step,h,inp]
private theorem zeroBudget {w} (R:Program) (η:ℕ→BitVec w) (k s:ℕ) (ops:List Op) (n:ℕ) (S:ℝ) (cost:SourceJobCells R η k s ops S) :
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

theorem solution (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ) (last i:ℕ)
    (o:Op) (got:σ[i]?=some o) {w:ℕ} (ω v:ℕ→BitVec w)
    (st c:BankConfig w) (before:ℕ) (S T:ℝ) :
    let op:=i+1;let L:=program R cap slice;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let p:=onlineReplay k cap σ i;let ctl:=p.1;let bg:=ctl.roles.background;let size:=prefixSize k σ B.start;let liveSize:=prefixSize k σ A.start
    let η:=laneWords B.tag v;let prior:=p.2.background;let z:=ctl.queue;let ar:=releasedEdit (some o)
    let m:=retiredCells L ω k σ B.start;let old:=m-sweptSlots m (phaseLength ctl.baseSize) ctl.age
    bankStart L ω [k] (σ.map Op.words) op=some st → bankRun L ω st before=c → ServiceBoundary R cap slice k σ last i ω v o c →
    SourceJobCells R η k size B.history T → SourceJobCells R (laneWords A.tag v) k liveSize A.history S →
    c.cells.support.card+10≤600*(1+nAt k σ op)+⌊S⌋₊+⌊T⌋₊+old := by
  intro op L A B p ctl bg size liveSize η prior z ar m old start path service mems liveCells
  obtain ⟨_,empty,fixed,clock,_,_,_,_,⟨h,_,launch,current⟩,initializer,⟨x,atX,_,liveBank⟩,⟨head,headLen,wf⟩,_,oldCount,_⟩:=service
  have ctlInfo:=online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp got).choose.le
  obtain ⟨ac,bc,ra⟩:=ctlInfo.1.distinct
  have idB:B.start=(phaseStarts k σ i).2:=rfl
  have scale:ctl.baseSize=size:=ctlInfo.1.baseSize
  have snap:ctl.frozen.view=textAt σ B.start:=ctlInfo.1.frozen
  have zc:ctl.queue=deferredQueue k σ B.start cap (i-B.start):=ctlInfo.1.queue
  have bLen:B.start≤σ.length:=ctlInfo.1.started.trans (List.getElem?_eq_some_iff.mp got).choose.le
  have count:=queueGrowth k cap σ i
  change ctl.queue.edits.length≤ctl.age ∧ ctl.logRev.length≤ctl.age at count
  have arrives:ar.length≤1:=by cases o <;>simp [ar,releasedEdit]
  have logs:(ctl.logRev.reverse++ar).length≤ctl.age+1:=by simp;omega
  have act:=ctlInfo.2 o got
  have liveData:p.2.live++[o]=A.history:=act.1
  obtain ⟨rest,prefixB⟩:=act.2
  have priorPrefix:prior<+:B.history:=⟨_,by rw [←prefixB,List.append_assoc]⟩
  have budgetA:(bankKeys c ctl.roles.live.val).card≤⌊S⌋₊:=
    floorOcc _ _ x _ liveBank.2.1 (budgetPrefix R _ k liveSize A.history (p.2.live++[o]) ⟨[],by simpa using liveData⟩ x atX S liveCells)
  have budgetB:(bankKeys c bg.val).card≤⌊T⌋₊:=by
    rcases initializer with ⟨_,_,_,_,data,_⟩|⟨_,_,_,_,_,y,src,_,data⟩
    · exact floorOcc c bg _ T data.2.1 (scale ▸ zeroBudget R η k size B.history _ T mems)
    · exact floorOcc c bg y T data.2.1 (budgetPrefix R η k size B.history prior priorPrefix y (scale ▸ src) T mems)
  have worker:=(native_fifo_linear_snapshot_footprint cap k flush hk σ valid i (List.getElem?_eq_some_iff.mp got).choose R h c (ctl.logRev.reverse++ar) launch (ctl.age+1) current logs).1
  have split:=(native_fifo_seven_bank_accounting R cap slice w ω [k] (σ.map Op.words) op st start before).2.2
  rw [path] at split
  have bankBound:=split ctl.roles ac (Ne.symm ra) bc head _ wf.queue
  simp only [List.length_map,List.length_append] at bankBound
  change (bankKeys c ctl.roles.retired.val).card=old at oldCount
  rw [oldCount] at bankBound
  change c.cells.support.card≤(bankKeys c ctl.roles.live.val).card+(bankKeys c bg.val).card+old+(bankKeys c snapshotBank).card+3*(z.edits.length+ar.length) at bankBound
  change (bankKeys c snapshotBank).card+3*(z.edits.length+1)+16≤600*(1+nAt k σ op) at worker
  omega

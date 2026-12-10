-- Prove2me | solution 1 for DynApproxIdx.Main.native_branch_on_fringe_job_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:03:11.509646+00:00
-- url     : https://prove2.me/submissions/5b0bf405-7fcf-4a9a-a4e6-e6e203a57a46

import Definitions.hex_a5.hex_9d.Def_DynApproxIdx_Main_NativeFringeModeDispatch
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM SignatureArena NativeFringeModeDispatch
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 2600000
private theorem keep (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R : ℕ} (s : NatState) (x : ℕ) (bound : x<R) : V R s (.lit x) x := ⟨bound,rfl⟩
private theorem regV {R : ℕ} (s : NatState) (r x : ℕ) (lo : r<64) (bound : x<R) (eq : s.mem r=x) : V R s (reg r) x := ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem setV {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by obtain ⟨fit,rfl⟩:=v;exact .set fit
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem rightAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private theorem subSign {w : ℕ} (a b : BitVec w) (ha : 2*a.toNat<2^w) (hb : 2*b.toNat<2^w) :
    (a-b).msb=decide (a.toNat<b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.msb_eq_true_iff_two_mul_ge,decide_eq_true_eq]
  by_cases lt : a.toNat<b.toNat
  · rw [BitVec.toNat_sub_of_lt lt];omega
  · rw [BitVec.toNat_sub_of_le (Nat.le_of_not_gt lt)];omega
private theorem stepOn {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n : ℕ) :
    run P ω s (n+1)=step P ω (run P ω s n) := Function.iterate_succ_apply' ..
private theorem assignAt {w : ℕ} (s : Config w) (i j : ℕ) (v : BitVec w) (h:j≠i) :
    (s.assign i v).mem j=s.mem j := by simp [Config.assign,Function.update_of_ne h]
private theorem assignCells {w : ℕ} (s : Config w) (i : ℕ) (v : BitVec w) :
    usedCells (s.assign i v) ≤ usedCells s+1 := by
  refine le_trans (Set.encard_le_encard (show {j : ℕ | (s.assign i v).mem j≠0} ⊆ insert i {j : ℕ | s.mem j≠0} from ?_)) (Set.encard_insert_le _ _)
  intro j hj
  by_cases eq:j=i
  · simp [eq]
  · apply Set.mem_insert_of_mem;simpa [Config.assign,Function.update_of_ne eq] using hj

private theorem branch {w pc both tag : ℕ} (width:2<w) (tags:tag=1 ∨ tag=2) (P : Program) (ω : ℕ→BitVec w)
    (s : Config w) (here : At P pc (test both)) (p:s.pc=pc) (v:(s.mem 55).toNat=tag) :
    let d:=run P ω s 3
    d.pc=(if tag=2 then both else pc+3) ∧ (∀i,i≠54 → d.mem i=s.mem i) ∧ d.input=s.input ∧ d.output=s.output ∧
    d.coinPos=s.coinPos ∧ (∀i<3,¬IsCompleted P (run P ω s i)) ∧ ∀i ≤ 3,(run P ω s i).coinPos=s.coinPos ∧ usedCells (run P ω s i) ≤ usedCells s+i := by
  let a:=s.assign 54 1
  let b:=a.assign 54 (a.mem 54-a.mem 55)
  let d:Config w:={b with pc:=if tag=2 then both else pc+3}
  have t0 : P[pc]?=some (.one 54) := by simpa [test] using here 0 (by simp [test])
  have t1 : P[pc+1]?=some (.sub 54 54 55) := here 1 (by simp [test])
  have t2 : P[pc+2]?=some (.bltz 54 both) := here 2 (by simp [test])
  have b0 : run P ω s 0=s := rfl
  have b1 : run P ω s 1=a := by rw [stepOn P ω s 0,b0];simp [step,p,t0,a]
  have apc : a.pc=pc+1 := by simp [a,Config.assign,p]
  have b2 : run P ω s 2=b := by rw [stepOn P ω s 1,b1];simp [step,apc,t1,b]
  have bpc : b.pc=pc+2 := by simp [b,Config.assign,apc,Nat.add_assoc]
  have a54 : (a.mem 54).toNat=1 := by simp [a,Config.assign,BitVec.toNat_one,show 0<w by omega]
  have a55 : (a.mem 55).toNat=tag := (congrArg BitVec.toNat (assignAt s 54 55 _ (by decide))).trans v
  have half : 4<2^w := (by decide : 4<2^3).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have sign : (b.mem 54).msb=decide (tag=2) := by
    change (a.mem 54-a.mem 55).msb=_
    rw [subSign _ _ (by omega) (by omega),a54,a55]
    rcases tags with rfl|rfl <;> decide
  have b3 : run P ω s 3=d := by
    rw [stepOn P ω s 2,b2]
    by_cases hit:tag=2 <;> simp [step,bpc,t2,sign,d,hit,Nat.add_assoc]
  have peak1 := assignCells s 54 1
  have peak2 := assignCells a 54 (a.mem 54-a.mem 55)
  rw [b3]
  refine ⟨rfl,fun i nr=>(assignAt a 54 i _ nr).trans (assignAt s 54 i _ nr),rfl,rfl,rfl,?_,?_⟩
  · intro j hj;interval_cases j
    · simp [b0,IsCompleted,p,t0]
    · simp [b1,IsCompleted,apc,t1]
    · simp [b2,IsCompleted,bpc,t2]
  · intro j hj
    have peakB : usedCells b ≤ usedCells s+2 := by
      exact peak2.trans (show usedCells a+1 ≤ usedCells s+2 from by rw [show (2:ℕ∞)=1+1 by decide,←add_assoc];exact add_le_add peak1 le_rfl)
    interval_cases j
    · rw [b0];simp
    · rw [b1];exact ⟨rfl,peak1⟩
    · rw [b2];exact ⟨rfl,peakB⟩
    · rw [b3];exact ⟨rfl,peakB.trans (add_le_add le_rfl (by decide : (2:ℕ∞) ≤ 3))⟩

theorem solution : NativeFringeModeDispatch.Spec := by
  intro σ w pc both out tag P ω s width wide low rangeCap tags r20 read here entry
  let a:=TemporarySideJournal.observe s
  let u:=a.put 62 (out+3)
  let v:=u.put 55 tag
  have first : BEval (cap σ) (.set 62 (reg 20+3)) a 1 u := by
    change BEval _ _ _ _ (a.put 62 (out+3))
    have rt:a.mem 20=out := r20
    rw [←rt];exact .set ⟨⟨Or.inl (by decide),rt.trans_lt (by omega)⟩,by change 3<cap σ;omega⟩
  have u20 : u.mem 20=out := (keep _ _ _ _ (by decide)).trans r20
  have raw : u.mem (u.mem 20+0)=tag := by rw [u20,Nat.add_zero,keep _ _ _ _ (by omega)];exact read
  have e : V (cap σ) u (cell 20 0) tag := by
    have eq : (cell 20 0).eval u.mem=tag := raw
    exact ⟨⟨⟨⟨Or.inl (by decide),u20.trans_lt (by omega)⟩,by change 0<cap σ;omega⟩,
      Or.inr (by change 128 ≤ u.mem 20+0;omega),eq.trans_lt (by omega)⟩,eq⟩
  have act : BEval (cap σ) load a 2 v := .seq first (setV e)
  have tail := rightAt (A:=load.emit.code pc) (B:=test both) here
  rw [blen] at tail
  obtain ⟨k,kt,point,link,inside,peak⟩:=
    native_command_link load (by simp [load,cell,pointer,Cmd.room,Expr.need]) σ w wide a v 2 act P ω pc s entry
      (leftAt here) ⟨fun _ _=>rfl,rfl,rfl⟩
  let q:=run P ω s k
  have midTag : (q.mem 55).toNat=tag := (link.mem 55 (.inl (by decide))).trans (by simp [v,NatState.put])
  obtain ⟨next,frame,di,doo,coin,alive,space⟩:=branch width tags P ω q tail point midTag
  let d:=run P ω q 3
  have reach : run P ω s (k+3)=d := by rw [Nat.add_comm k 3,run,Function.iterate_add_apply];rfl
  have lowFrame (i : ℕ) (g:Outside 64 i) (quiet:i∉changed) : d.mem i=s.mem i := by
    have h : i≠54 ∧ i≠55 ∧ i≠62 := by simpa [changed] using quiet
    exact (frame i h.1).trans (BitVec.eq_of_toNat_eq ((link.mem i g).trans ((keep _ _ _ _ h.2.1).trans (keep _ _ _ _ h.2.2))))
  refine ⟨k+3,by omega,?_⟩
  rw [reach]
  refine ⟨next,(congrArg BitVec.toNat (frame 62 (by decide))).trans ((link.mem 62 (.inl (by decide))).trans (by simp [u,v,NatState.put])),
    di.trans link.input,doo.trans link.output,lowFrame,?_,?_⟩
  · intro j hj
    by_cases small : j<k
    · exact (inside _ small).2.2
    have eq : run P ω s j=run P ω q (j-k) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq];exact alive _ (by omega)
  · intro j hj
    by_cases small : j ≤ k
    · obtain ⟨co,sz⟩:=peak j small
      have cast : (↑j:ℕ∞) ≤ ↑(k+3) := by exact_mod_cast hj
      exact ⟨co,sz.trans (add_le_add le_rfl cast)⟩
    have eq : run P ω s j=run P ω q (j-k) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq]
    obtain ⟨cp,sz⟩:=peak k le_rfl
    have tailCoin := (space (j-k) (by omega)).1
    have cast : (↑(j-k):ℕ∞) ≤ ↑(3:ℕ) := by exact_mod_cast (show j-k ≤ 3 by omega)
    exact ⟨tailCoin.trans cp,by
      calc
        _ ≤ usedCells q+↑(j-k) := (space _ (by omega)).2
        _ ≤ usedCells s+↑k+3 := add_le_add sz cast
        _ = _ := by push_cast;abel⟩

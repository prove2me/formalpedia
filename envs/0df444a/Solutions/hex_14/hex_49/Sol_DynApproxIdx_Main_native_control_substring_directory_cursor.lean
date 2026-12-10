-- Prove2me | solution 1 for DynApproxIdx.Main.native_control_substring_directory_cursor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:32:54.402031+00:00
-- url     : https://prove2.me/submissions/590b9a60-0b4b-47c1-a092-3320077a11a6

import Definitions.hex_64.hex_a1.Def_DynApproxIdx_Main_NativeFringePhaseControl
import Theorems.hex_bf.hex_66.Thm_DynApproxIdx_Main_native_branch_on_two_bounded_words
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeFringePhaseControl
open SignatureArena (cell pointer)
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private def Progress {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem observed {w : ℕ} (s : Config w) : Matches (observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

private theorem stepOn {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n : ℕ) :
    run P ω s (n+1)=step P ω (run P ω s n) := Function.iterate_succ_apply' ..

theorem solution : NativeFringePhaseControl.Spec := by
  refine ⟨?_,?_⟩
  · intro σ w pc yes no x stop h P ω s h0 hcap fit xa sa r23 r63 end_ wide here entry
    let v:=observe s
    let g:=v.put 58 stop
    have read : (cell 63 11).eval v.mem=stop := by
      change v.mem (v.mem 63+11)=stop
      have h' : v.mem 63=h := r63
      rw [h'];exact end_
    have sm : (cell 63 11).small (cap σ) v.mem :=
      ⟨⟨⟨Or.inl (by decide),by change (s.mem 63).toNat<cap σ;omega⟩,by change 11<cap σ;omega⟩,
        Or.inr (by change 128 ≤ (s.mem 63).toNat+11;omega),read.trans_lt fit⟩
    have tr : BEval (cap σ) loadEnd v 1 g := by
      change BEval _ (.set 58 (cell 63 11)) _ _ (v.put 58 stop)
      rw [←read]
      exact .set sm
    have room : loadEnd.room := by dsimp [loadEnd,Cmd.room,cell,pointer,Expr.need];decide
    obtain ⟨k,kt,point,link,inside,peaks⟩:=native_command_link _ room σ w wide v g 1 tr P ω pc s entry (leftAt here) (observed s)
    let u:=run P ω s k
    have next : At P (pc+loadEnd.emit.size) (NativeBranchBoundedUnsigned.code 54 23 58 yes no) := by
      have h':=afterAt (A:=loadEnd.emit.code pc) (B:=NativeBranchBoundedUnsigned.code 54 23 58 yes no) here
      rw [blen] at h';exact h'
    have u23 : (u.mem 23).toNat=x := (link.mem 23 (.inl (by decide))).trans ((putEq _ _ _ _ (by decide)).trans r23)
    have u58 : (u.mem 58).toNat=stop := (link.mem 58 (.inl (by decide))).trans (by simp [g,NatState.put])
    let b:=NativeBranchBoundedUnsigned.ticks x stop
    obtain ⟨hit,frame,ui,uo,op2,pk2⟩:=native_branch_on_two_bounded_words w (pc+loadEnd.emit.size) 54 23 58 x stop yes no P ω u next point u23 u58 xa sa
    have bFloor : 1 ≤ b := by unfold b NativeBranchBoundedUnsigned.ticks;split <;> omega
    have bCap : b ≤ 3 := by unfold b NativeBranchBoundedUnsigned.ticks;split <;> omega
    have p1 : Progress P ω s k 0 := ⟨fun i hi=>(inside i hi).2.2,fun i hi=>by
      simpa using (peaks i hi).2.trans (add_le_add le_rfl (by exact_mod_cast hi))⟩
    have p2 : Progress P ω u b 0 := ⟨op2,fun i hi=>by simpa using (pk2 i hi).2.trans (add_le_add le_rfl (by exact_mod_cast bFloor))⟩
    have full:=join P ω s k b 0 0 p1 p2
    refine ⟨k+b,by unfold guardCost;omega,?_⟩
    dsimp only
    rw [splitTime P ω s k b]
    refine ⟨hit,?_,ui.trans link.input,uo.trans link.output,full.1,?_⟩
    · intro i outside a b
      exact (frame i a).trans (BitVec.eq_of_toNat_eq ((link.mem i outside).trans (putEq _ _ _ _ b)))
    · intro i hi
      refine ⟨?_,by simpa using full.2 i hi⟩
      by_cases q:i≤k
      · exact (peaks i q).1
      rw [show i=k+(i-k) by omega,splitTime]
      exact ((pk2 (i-k) (by omega)).1).trans (peaks k le_rfl).1
  · intro σ w pc root x P ω s fit addr wide here entry
    let u:=observe s
    let v:=u.put 23 (x+12)
    have value : (reg 23+12 : Expr).eval u.mem=x+12 := by change (s.mem 23).toNat+12=x+12;rw [addr]
    have small : (reg 23+12 : Expr).small (cap σ) u.mem :=
      ⟨⟨Or.inl (by decide),by change (s.mem 23).toNat<cap σ;omega⟩,by change 12<cap σ;omega⟩
    have tr : BEval (cap σ) advanceCursor u 1 v := by
      change BEval _ (.set 23 (reg 23+12)) _ _ (u.put 23 (x+12))
      rw [←value]
      exact .set small
    have room : advanceCursor.room := by dsimp [advanceCursor,Cmd.room,Expr.need];decide
    obtain ⟨k,kt,point,link,inside,peaks⟩:=native_command_link _ room σ w wide u v 1 tr P ω pc s entry (leftAt here) (observed s)
    let a:=run P ω s k
    let d:Config w:={a with pc:=root}
    have jump : P[a.pc]?=some (.jmp root) := by
      rw [point]
      have sub:=afterAt (A:=advanceCursor.emit.code pc) (B:=[(Instr.jmp root)]) here
      rw [blen] at sub
      simpa using sub 0 (by simp)
    have reach : run P ω s (k+1)=d := by rw [stepOn P ω s k,step,jump]
    have open_ : ¬IsCompleted P a := by
      rintro ⟨⟨i,hi⟩,_⟩
      rw [jump] at hi
      cases hi
    refine ⟨k+1,by unfold advanceCost;omega,?_⟩
    dsimp only
    rw [reach]
    refine ⟨rfl,(link.mem 23 (.inl (by decide))).trans (by simp [v,NatState.put]),?_,link.input,link.output,?_,?_⟩
    · intro i outside neq
      exact BitVec.eq_of_toNat_eq ((link.mem i outside).trans (putEq _ _ _ _ neq))
    · intro i hi
      by_cases e:i=k
      · rw [e];exact open_
      · exact (inside i (by omega)).2.2
    · intro i hi
      have more : (↑k:ℕ∞) ≤ ↑(k+1) := by exact_mod_cast (show k≤k+1 by omega)
      by_cases q:i≤k
      · exact ⟨(peaks i q).1,(peaks i q).2.trans (add_le_add le_rfl (by exact_mod_cast (show i≤k+1 by omega)))⟩
      rw [show i=k+1 by omega,reach]
      exact ⟨(peaks k le_rfl).1,(peaks k le_rfl).2.trans (add_le_add le_rfl more)⟩

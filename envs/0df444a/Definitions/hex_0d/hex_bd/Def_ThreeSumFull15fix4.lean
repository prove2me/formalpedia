-- Prove2me | Definitions.hex_0d.hex_bd.Def_ThreeSumFull15fix4
-- name    : ThreeSumFull15fix4
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:07:41.703673+00:00
-- url     : https://prove2.me/theorems/0dbdb0df-cb2e-58d5-8b5e-185d70e74362
-- title:
--   ThreeSumFull15fix4
-- statement:
--   ThreeSumFull15fix4 is the next chunk in the ThreeSumFull development, following the published chunk ThreeSumFull14fix4. It contains the same statements and proofs as the staged 15fix4 development importing only the published 14fix4 predecessor.

import Definitions.hex_d3.hex_96.Def_ThreeSumFull14fix4
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightBandCandidatesCell (from Submission/Submission/ThreeSum/LightBandCandidatesCell.lean) -/

/-! # Actual four-cell flagged owner records -/

namespace ThreeSum.LightBandCandidatesCell

open Light BandCandidateRows

set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

def tail (mode : Mode) : Stmt :=
  (Stmt.seq (
  .store (v 3) (v 4) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 3 ) ( k 1))) (match mode with | .bc => v 5 | _ => v 1) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 3 ) ( k 2))) (match mode with | .bc => v 1 | .ab => v 2 | .ac => v 5) ) (
  .store ((Expr.op Op.add (v 3 ) ( k 3))) (match mode with | .ab => v 5 | _ => v 2)
))))

/-- Lookup result, outer coordinate, inner coordinate, output pointer. -/
def body (mode : Mode) : Stmt :=
  (Stmt.seq (
  .set 4 (k 0) ) (Stmt.seq (
  .set 5 (k 0) ) (Stmt.seq (
  .ite ((Cond.lt (k 0 ) ( v 0))) ((Stmt.seq (.set 4 (k 1) ) ( .set 5 ((Expr.op Op.sub (v 0 ) ( k 1)))))) .skip ) (
  tail mode
))))

def time : ℕ := 220

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {r i j dst U : ℕ}

theorem meets {pMain : ℕ} (mode : Mode)
    (hmain : P[pMain]?=some (body mode))
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : dst+4 ≤ lim.space)
    (hword : ((U+10 : ℕ) : ℤ) ≤ lim.word)
    (hr : r ≤ U) (hi : i ≤ U) (hj : j ≤ U) :
    Meets lim P pMain d [r,i,j,dst] μ time
      (fun _ ν => Seg ν dst (make mode i j r).cells∧ SameOutside μ ν dst 4) := by
  have hrWord : (r : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : r ≤ U+10)).trans hword
  have hiWord : (i : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : i ≤ U+10)).trans hword
  have hjWord : (j : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : j ≤ U+10)).trans hword
  have h1Word : (1 : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : 1 ≤ U+10)).trans hword
  have htail (flag z : ℕ) (hflag : flag=if 0 < r then 1 else 0) (hz : z=r-1) :
      Ends lim P d (tail mode) ⟨frame [r,i,j,dst,flag,z],μ⟩ 140
        (fun σ => Seg σ.mem dst (make mode i j r).cells∧ SameOutside μ σ.mem dst 4) := by
    have hf : flag ≤ 1 := by rw [hflag]; split_ifs <;> omega
    have hzU : z ≤ U := by omega
    have hfWord : (flag : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hf).trans h1Word
    have hzWord : (z : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : z ≤ U+10)).trans hword
    cases mode
    · unfold tail
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (flag : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (z : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+2) (i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+3) (j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [make,Record.cells,seg_cons,← hflag,← hz,Nat.add_assoc],by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩
    · unfold tail
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (flag : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+2) (j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+3) (z : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [make,Record.cells,seg_cons,← hflag,← hz,Nat.add_assoc],by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩
    · unfold tail
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (flag : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+2) (z : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+3) (j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [make,Record.cells,seg_cons,← hflag,← hz,Nat.add_assoc],by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ) < (r : ℤ)) (fun hp => ?_) (fun hp => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hrp : 0 < r := by omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (r-1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus (refine Ends.pieceLast (htail 1 (r-1) (by simp [hrp]) rfl) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  · have hr0 : r=0 := by omega
    (focus (refine Ends.pieceLast (htail 0 0 (by simp [hr0]) (by simp [hr0])) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))

end ThreeSum.LightBandCandidatesCell
end

section
/-! unit: Submission.ThreeSum.LightBandCandidatesRow (from Submission/Submission/ThreeSum/LightBandCandidatesRow.lean) -/

/-! # One actual row of flagged band-owner records -/

namespace ThreeSum.LightBandCandidatesRow

open Light BandCandidateRows

set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

def body (pCell : ℕ) : Stmt :=
  .for 4 (v 2) (
    (Stmt.seq (
    .set 5 (M ((Expr.op Op.add (v 0 ) ( v 4)))) ) (
    .call pCell [v 5,v 3,v 4,(Expr.op Op.add (v 1 ) ( (Expr.op Op.mul (k 4 ) ( v 4))))] 6)))

def time (n : ℕ) : ℕ := n*(LightBandCandidatesCell.time+100)+6

def Inv (μ : ℕ → ℤ) (mode : Mode) (f : ℕ → ℕ)
    (src dst n outer j : ℕ) (σ : State) : Prop :=
  ∃ (x r : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [src,dst,n,outer,j,x,r],ν⟩ ∧
    (∀ k < j, Seg ν (dst+4*k) (make mode outer k (f k)).cells) ∧
    SameOutside μ ν dst (4*n)

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {src dst n outer U : ℕ} {f : ℕ → ℕ}

theorem meets {pMain pCell : ℕ} (mode : Mode)
    (hmain : P[pMain]?=some (body pCell))
    (hcell : P[pCell]?=some (LightBandCandidatesCell.body mode))
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsrc : src+n ≤ dst) (hspace : dst+4*n ≤ lim.space)
    (hword : ((U+10 : ℕ) : ℤ) ≤ lim.word)
    (hn : n ≤ U) (houter : outer ≤ U)
    (hf : ∀ j < n, f j ≤ U) (hread : ∀ j < n, μ (src+j)=(f j : ℤ)) :
    Meets lim P pMain d [src,dst,n,outer] μ (time n)
      (fun _ ν =>
        (∀ j < n, Seg ν (dst+4*j) (make mode outer j (f j)).cells) ∧
        SameOutside μ ν dst (4*n)) := by
  have hnWord : (n : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : n ≤ U+10)).trans hword
  have hoWord : (outer : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : outer ≤ U+10)).trans hword
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ mode f src dst n outer) n
    (LightBandCandidatesCell.time+92) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,0,μ,?_,?_,SameOutside.refl⟩
    · simp [update_frame_setLocal]
      exact (frame_append_zeros [src,dst,n,outer,0] 2).symm
    · intro k hk; omega
  case round =>
    rintro j _ hj _ ⟨x,r,ν,rfl,written,kept⟩
    have hjWord : (j : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : j ≤ U+10)).trans hword
    have hfWord : (f j : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by have := hf j hj; omega : f j ≤ U+10)).trans hword
    have hread' : ν (src+j)=(f j : ℤ) := by
      rw [kept _ (Or.inl (by omega))]
      exact hread j hj
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (f j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread', ]; first | omega | (ring_nf; omega)) | omega | (simp [hread'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hc := LightBandCandidatesCell.meets (d := d+1) (μ := ν)
      (r := f j) (i := outer) (j := j) (dst := dst+4*j)
      mode hcell hw (by omega) hword (hf j hj) houter (by omega)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandCandidatesCell.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBandCandidatesCell.time] <;> omega)
      on_goal -1 => (rintro value ν₁ ⟨hrow,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,f j,value,ν₁,by simp [update_frame_setLocal],?_,?_⟩
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact (written k hk).of_sameOutside hkeep (Or.inl (by simp [Record.cells]; omega))
      · exact hrow
    · intro a ha
      rw [hkeep a (by unfold Outside at *; omega),kept a ha]
  case done =>
    rintro _ _ ⟨x,r,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro j _ _ _ ⟨x,r,ν,rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

end ThreeSum.LightBandCandidatesRow
end

section
/-! unit: Submission.ThreeSum.LightBandCandidatesTable (from Submission/Submission/ThreeSum/LightBandCandidatesTable.lean) -/

/-! # Actual rectangular owner records with two nested loops -/

namespace ThreeSum.LightBandCandidatesTable

open Light BandCandidateRows

set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

def body (pRow : ℕ) : Stmt :=
  .for 4 (v 2) (
    .call pRow [(Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 4 ) ( v 3)))),(Expr.op Op.add (v 1 ) ( (Expr.op Op.mul (k 4 ) ( ((Expr.op Op.mul (v 4 ) ( v 3))))))),v 3,v 4] 5)

def time (m n : ℕ) : ℕ := m*(LightBandCandidatesRow.time n+100)+6

def Inv (μ : ℕ → ℤ) (mode : Mode) (f : ℕ → ℕ → ℕ)
    (src dst m n i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [src,dst,m,n,i,r],ν⟩ ∧
    (∀ x < i, ∀ y < n, Seg ν (dst+4*(x*n+y)) (make mode x y (f x y)).cells) ∧
    SameOutside μ ν dst (4*(m*n))

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {src dst m n U : ℕ} {f : ℕ → ℕ → ℕ}

theorem meets {pMain pRow pCell : ℕ} (mode : Mode)
    (hmain : P[pMain]?=some (body pRow))
    (hrow : P[pRow]?=some (LightBandCandidatesRow.body pCell))
    (hcell : P[pCell]?=some (LightBandCandidatesCell.body mode))
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hsrc : src+m*n ≤ dst) (hspace : dst+4*(m*n) ≤ lim.space)
    (hword : ((U+10 : ℕ) : ℤ) ≤ lim.word) (hm : m ≤ U) (hn : n ≤ U)
    (hf : ∀ i < m, ∀ j < n, f i j ≤ U)
    (hread : ∀ i < m, ∀ j < n, μ (src+i*n+j)=(f i j : ℤ)) :
    Meets lim P pMain d [src,dst,m,n] μ (time m n)
      (fun _ ν =>
        (∀ i < m, ∀ j < n, Seg ν (dst+4*(i*n+j)) (make mode i j (f i j)).cells) ∧
        SameOutside μ ν dst (4*(m*n))) := by
  have hmWord : (m : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : m ≤ U+10)).trans hword
  have hnWord : (n : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : n ≤ U+10)).trans hword
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ mode f src dst m n) m
    (LightBandCandidatesRow.time n+92) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · simp [update_frame_setLocal]
      exact (frame_append_zeros [src,dst,m,n,0] 1).symm
    · intro x hx; omega
  case round =>
    rintro i _ hi _ ⟨r,ν,rfl,written,kept⟩
    have hprod := Nat.mul_le_mul_right n (show i+1 ≤ m by omega)
    simp only [Nat.add_mul,Nat.one_mul] at hprod
    have hmulWord : (i : ℤ)*(n : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show i*n ≤ lim.space by omega) :
        (i : ℤ)*(n : ℤ) ≤ (lim.space : ℤ)).trans hw
    have hmulNonneg : (0 : ℤ) ≤ (i : ℤ)*(n : ℤ) := by positivity
    have hfourWord : 4*((i : ℤ)*(n : ℤ)) ≤ lim.word :=
      (by exact_mod_cast (show 4*(i*n) ≤ lim.space by omega) :
        4*((i : ℤ)*(n : ℤ)) ≤ (lim.space : ℤ)).trans hw
    have hfourNonneg : (0 : ℤ) ≤ 4*((i : ℤ)*(n : ℤ)) := by positivity
    have hread' : ∀ j < n, ν (src+i*n+j)=(f i j : ℤ) := by
      intro j hj
      rw [kept _ (Or.inl (by omega))]
      exact hread i hi j hj
    have hc := LightBandCandidatesRow.meets (d := d+1) (μ := ν)
      (src := src+i*n) (dst := dst+4*(i*n)) (n := n) (outer := i) (f := f i)
      mode hrow hcell hw (by omega) (by omega) (by omega) hword hn (by omega)
      (hf i hi) hread'
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandCandidatesRow.time, LightBandCandidatesCell.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> omega)
      on_goal -1 => (rintro value ν₁ ⟨hrows,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,value,ν₁,by simp [update_frame_setLocal],?_,?_⟩
    · intro x hx y hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
      · have hxy := index_lt hx hy
        exact (written x hx y hy).of_sameOutside hkeep
          (Or.inl (by simp [Record.cells]; omega))
      · simpa only [show dst+4*(x*n)+4*y=dst+4*(x*n+y) by ring] using hrows y hy
    · intro a ha
      rw [hkeep a (by unfold Outside at *; omega),kept a ha]
  case done =>
    rintro _ _ ⟨r,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r,ν,rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

theorem meets_segment {pMain pRow pCell : ℕ} (mode : Mode)
    (hmain : P[pMain]?=some (body pRow))
    (hrow : P[pRow]?=some (LightBandCandidatesRow.body pCell))
    (hcell : P[pCell]?=some (LightBandCandidatesCell.body mode))
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hsrc : src+m*n ≤ dst) (hspace : dst+4*(m*n) ≤ lim.space)
    (hword : ((U+10 : ℕ) : ℤ) ≤ lim.word) (hm : m ≤ U) (hn : n ≤ U)
    (hf : ∀ i < m, ∀ j < n, f i j ≤ U)
    (hread : ∀ i < m, ∀ j < n, μ (src+i*n+j)=(f i j : ℤ)) :
    Meets lim P pMain d [src,dst,m,n] μ (time m n)
      (fun _ ν => Seg ν dst (cells (rect m n (fun i j => make mode i j (f i j)))) ∧
        SameOutside μ ν dst (4*(m*n))) :=
  (meets mode hmain hrow hcell hw hd hsrc hspace hword hm hn hf hread).mono le_rfl
    (fun _ _ h => ⟨seg_rect _ h.1,h.2⟩)

def program (mode : Mode) : Program :=
  [body 1,LightBandCandidatesRow.body 2,LightBandCandidatesCell.body mode]

end ThreeSum.LightBandCandidatesTable
end

section
/-! unit: Submission.ThreeSum.LightBandCandidates (from Submission/Submission/ThreeSum/LightBandCandidates.lean) -/

/-!
# All actual flagged band-owner records

The fixed program reads the three retained rectangular lookup tables and
writes one four-cell record for each cell, in the same BC, AB, AC order.
The record position is its permanent owner-slot identity.
-/

namespace ThreeSum.LightBandCandidates

open Light BandEnumeration BandCandidateRows

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def body (pBC pAB pAC : ℕ) : Stmt :=
  (Stmt.seq (
  .set 5 ((Expr.op Op.mul (v 3 ) ( v 4))) ) (Stmt.seq (
  .set 6 ((Expr.op Op.mul (v 2 ) ( v 3))) ) (Stmt.seq (
  .set 7 ((Expr.op Op.mul (v 2 ) ( v 4))) ) (Stmt.seq (
  .set 8 ((Expr.op Op.add (Expr.op Op.add (v 5 ) ( v 6 )) ( v 7))) ) (Stmt.seq (
  .call pBC [v 0,v 1,v 3,v 4] 9 ) (Stmt.seq (
  .call pAB [(Expr.op Op.add (v 0 ) ( v 5)),(Expr.op Op.add (v 1 ) ( (Expr.op Op.mul (k 4 ) ( v 5)))),v 2,v 3] 9 ) (Stmt.seq (
  .call pAC [(Expr.op Op.add (Expr.op Op.add (v 0 ) ( v 5 )) ( v 6)),(Expr.op Op.add (v 1 ) ( (Expr.op Op.mul (k 4 ) ( ((Expr.op Op.add (v 5 ) ( v 6))))))),v 2,v 4] 9 ) (
  .set 0 (v 8)
))))))))

def time (a b c : ℕ) : ℕ :=
  LightBandCandidatesTable.time b c+LightBandCandidatesTable.time a b+
    LightBandCandidatesTable.time a c+250

def word (a b c : ℕ) : ℕ := a+b+c+10

def space (dst a b c : ℕ) : ℕ := dst+4*LightBandEnumeration.count a b c

structure Procs (P : Program) (pMain : ℕ) where
  pBC : ℕ
  pAB : ℕ
  pAC : ℕ
  pRowBC : ℕ
  pRowAB : ℕ
  pRowAC : ℕ
  pCellBC : ℕ
  pCellAB : ℕ
  pCellAC : ℕ
  bc : P[pBC]?=some (LightBandCandidatesTable.body pRowBC)
  ab : P[pAB]?=some (LightBandCandidatesTable.body pRowAB)
  ac : P[pAC]?=some (LightBandCandidatesTable.body pRowAC)
  rowBC : P[pRowBC]?=some (LightBandCandidatesRow.body pCellBC)
  rowAB : P[pRowAB]?=some (LightBandCandidatesRow.body pCellAB)
  rowAC : P[pRowAC]?=some (LightBandCandidatesRow.body pCellAC)
  cellBC : P[pCellBC]?=some (LightBandCandidatesCell.body .bc)
  cellAB : P[pCellAB]?=some (LightBandCandidatesCell.body .ab)
  cellAC : P[pCellAC]?=some (LightBandCandidatesCell.body .ac)
  main : P[pMain]?=some (body pBC pAB pAC)

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {src dst : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain) (A B C : Family)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hsrc : src+LightBandEnumeration.count A.size B.size C.size ≤ dst)
    (hspace : space dst A.size B.size C.size ≤ lim.space)
    (hword : (word A.size B.size C.size : ℤ) ≤ lim.word)
    (htables : LightBandEnumeration.Tables μ src A B C) :
    Meets lim P pMain d [src,dst,A.size,B.size,C.size] μ (time A.size B.size C.size)
      (fun r ν => r=(LightBandEnumeration.count A.size B.size C.size : ℤ) ∧
        Seg ν dst (cells (records A B C)) ∧
        SameOutside μ ν dst (4*LightBandEnumeration.count A.size B.size C.size)) := by
  let U := A.size+B.size+C.size
  let bcN := B.size*C.size
  let abN := A.size*B.size
  let acN := A.size*C.size
  have hcount : LightBandEnumeration.count A.size B.size C.size=bcN+abN+acN := rfl
  have hsrc' : src+bcN+abN+acN ≤ dst := by simpa only [hcount,Nat.add_assoc] using hsrc
  have hspace' : dst+4*(bcN+abN+acN) ≤ lim.space := hspace
  have hAU : A.size ≤ U := by unfold U; omega
  have hBU : B.size ≤ U := by unfold U; omega
  have hCU : C.size ≤ U := by unfold U; omega
  have hwordU : ((U+10 : ℕ) : ℤ) ≤ lim.word := hword
  have hAWord : (A.size : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : A.size ≤ U+10)).trans hwordU
  have hBWord : (B.size : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : B.size ≤ U+10)).trans hwordU
  have hCWord : (C.size : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : C.size ≤ U+10)).trans hwordU
  have hbcWord : (B.size : ℤ)*(C.size : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show bcN ≤ lim.space by omega) :
      (B.size : ℤ)*(C.size : ℤ) ≤ (lim.space : ℤ)).trans hw
  have habWord : (A.size : ℤ)*(B.size : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show abN ≤ lim.space by omega) :
      (A.size : ℤ)*(B.size : ℤ) ≤ (lim.space : ℤ)).trans hw
  have hacWord : (A.size : ℤ)*(C.size : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show acN ≤ lim.space by omega) :
      (A.size : ℤ)*(C.size : ℤ) ≤ (lim.space : ℤ)).trans hw
  have hbcNonneg : (0 : ℤ) ≤ (B.size : ℤ)*(C.size : ℤ) := by positivity
  have habNonneg : (0 : ℤ) ≤ (A.size : ℤ)*(B.size : ℤ) := by positivity
  have hacNonneg : (0 : ℤ) ≤ (A.size : ℤ)*(C.size : ℤ) := by positivity
  have hbcBound : ∀ j < B.size, ∀ k < C.size,
      LightBandLookup.result A.lower A.upper A.size (C.lower k-B.upper j) ≤ U := by
    intro j _ k _
    exact (LightBandLookup.result_le _ _ _ _ A.sorted).trans hAU
  have habBound : ∀ i < A.size, ∀ j < B.size,
      LightBandLookup.result C.lower C.upper C.size (A.lower i+B.lower j) ≤ U := by
    intro i _ j _
    exact (LightBandLookup.result_le _ _ _ _ C.sorted).trans hCU
  have hacBound : ∀ i < A.size, ∀ k < C.size,
      LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i) ≤ U := by
    intro i _ k _
    exact (LightBandLookup.result_le _ _ _ _ B.sorted).trans hBU
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (bcN : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bcN, ]; first | omega | (ring_nf; omega)) | omega | (simp [bcN] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, bcN] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (abN : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abN, ]; first | omega | (ring_nf; omega)) | omega | (simp [abN] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, abN] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (acN : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, acN, ]; first | omega | (ring_nf; omega)) | omega | (simp [acN] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, acN] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (bcN+abN+acN : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hcBC := LightBandCandidatesTable.meets_segment (d := d+1) (μ := μ)
    (src := src) (dst := dst) .bc S.bc S.rowBC S.cellBC hw (by omega)
    (by change src+bcN ≤ dst; omega) (by change dst+4*bcN ≤ lim.space; omega)
    hwordU hBU hCU hbcBound htables.1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcBC _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcBC ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandCandidatesTable.time, LightBandCandidatesRow.time, LightBandCandidatesCell.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBandCandidatesTable.time, LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBandCandidatesTable.time, LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> omega)
      on_goal -1 => (rintro unused ν₁ ⟨hbc,hkeepBC⟩; try with_unfolding_none refine Ends.skip ?_))
  have habRead : ∀ i < A.size, ∀ j < B.size,
      ν₁ (src+bcN+i*B.size+j)=
        (LightBandLookup.result C.lower C.upper C.size (A.lower i+B.lower j) : ℤ) := by
    intro i hi j hj
    have hh := index_lt hi hj
    rw [hkeepBC _ (Or.inl (by change i*B.size+j < abN at hh; omega))]
    exact htables.2.1 i hi j hj
  have hcAB := LightBandCandidatesTable.meets_segment (d := d+1) (μ := ν₁)
    (src := src+bcN) (dst := dst+4*bcN) .ab S.ab S.rowAB S.cellAB hw (by omega)
    (by change src+bcN+abN ≤ dst+4*bcN; omega)
    (by change dst+4*bcN+4*abN ≤ lim.space; omega)
    hwordU hAU hBU habBound habRead
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcAB _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcAB ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandCandidatesTable.time, LightBandCandidatesRow.time, LightBandCandidatesCell.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBandCandidatesTable.time, LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBandCandidatesTable.time, LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> omega)
      on_goal -1 => (rintro unused ν₂ ⟨hab,hkeepAB⟩; try with_unfolding_none refine Ends.skip ?_))
  have hacRead : ∀ i < A.size, ∀ k < C.size,
      ν₂ (src+bcN+abN+i*C.size+k)=
        (LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i) : ℤ) := by
    intro i hi k hk
    have hh := index_lt hi hk
    rw [hkeepAB _ (Or.inl (by change i*C.size+k < acN at hh; omega)),
      hkeepBC _ (Or.inl (by change i*C.size+k < acN at hh; omega))]
    exact htables.2.2 i hi k hk
  have hcAC := LightBandCandidatesTable.meets_segment (d := d+1) (μ := ν₂)
    (src := src+bcN+abN) (dst := dst+4*(bcN+abN)) .ac S.ac S.rowAC S.cellAC hw (by omega)
    (by change src+bcN+abN+acN ≤ dst+4*(bcN+abN); omega)
    (by change dst+4*(bcN+abN)+4*acN ≤ lim.space; omega)
    hwordU hAU hCU hacBound hacRead
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcAC _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcAC ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandCandidatesTable.time, LightBandCandidatesRow.time, LightBandCandidatesCell.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBandCandidatesTable.time, LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBandCandidatesTable.time, LightBandCandidatesRow.time, LightBandCandidatesCell.time] <;> omega)
      on_goal -1 => (rintro unused ν₃ ⟨hac,hkeepAC⟩; try with_unfolding_none refine Ends.skip ?_))
  have hbc' : Seg ν₃ dst (cells (rect B.size C.size (BandCandidateRows.bc A B C))) := by
    apply (hbc.of_sameOutside hkeepAB (Or.inl (by rw [cells_length,rect_length]))).of_sameOutside
      hkeepAC (Or.inl (by rw [cells_length,rect_length]; change dst+4*bcN ≤ dst+4*(bcN+abN); omega))
  have hab' : Seg ν₃ (dst+4*bcN) (cells (rect A.size B.size (BandCandidateRows.ab A B C))) :=
    hab.of_sameOutside hkeepAC (Or.inl (by
      rw [cells_length,rect_length]
      change dst+4*bcN+4*abN ≤ dst+4*(bcN+abN)
      omega))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBandEnumeration.count A.size B.size C.size : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_⟩
  · rw [records,cells,List.flatMap_append,List.flatMap_append]
    change Seg ν₃ dst (cells (rect B.size C.size (BandCandidateRows.bc A B C)) ++
      (cells (rect A.size B.size (BandCandidateRows.ab A B C)) ++ cells (rect A.size C.size (BandCandidateRows.ac A B C))))
    apply seg_append.mpr
    refine ⟨hbc',?_⟩
    rw [cells_length,rect_length]
    apply seg_append.mpr
    refine ⟨hab',?_⟩
    rw [cells_length,rect_length]
    change Seg ν₃ (dst+4*bcN+4*abN)
      (cells (rect A.size C.size (fun i k => make .ac i k
        (LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i)))))
    rw [show dst+4*bcN+4*abN=dst+4*(bcN+abN) by ring]
    exact hac
  · intro a ha
    change ν₃ a=μ a
    unfold Outside at ha
    rw [hkeepAC a (by unfold Outside; rw [hcount] at ha; omega),
      hkeepAB a (by unfold Outside; rw [hcount] at ha; omega),
      hkeepBC a (by unfold Outside; rw [hcount] at ha; omega)]

def program : Program :=
  [body 1 2 3,LightBandCandidatesTable.body 4,LightBandCandidatesTable.body 5,
    LightBandCandidatesTable.body 6,LightBandCandidatesRow.body 7,
    LightBandCandidatesRow.body 8,LightBandCandidatesRow.body 9,
    LightBandCandidatesCell.body .bc,LightBandCandidatesCell.body .ab,LightBandCandidatesCell.body .ac]

def programProcs : Procs program 0 :=
  ⟨1,2,3,4,5,6,7,8,9,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets (A B C : Family)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hsrc : src+LightBandEnumeration.count A.size B.size C.size ≤ dst)
    (hspace : space dst A.size B.size C.size ≤ lim.space)
    (hword : (word A.size B.size C.size : ℤ) ≤ lim.word)
    (htables : LightBandEnumeration.Tables μ src A B C) :
    Meets lim program 0 d [src,dst,A.size,B.size,C.size] μ (time A.size B.size C.size)
      (fun r ν => r=(LightBandEnumeration.count A.size B.size C.size : ℤ) ∧
        Seg ν dst (cells (records A B C)) ∧
        SameOutside μ ν dst (4*LightBandEnumeration.count A.size B.size C.size)) :=
  programProcs.meets A B C hw hd hsrc hspace hword htables

theorem time_bound (a b c : ℕ) :
    time a b c ≤ 1000*(LightBandEnumeration.count a b c+a+b+c+1) := by
  unfold time LightBandCandidatesTable.time LightBandCandidatesRow.time
    LightBandCandidatesCell.time LightBandEnumeration.count
  nlinarith

end ThreeSum.LightBandCandidates
end

section
/-! unit: Submission.ThreeSum.LightBandRawAStep (from Submission/Submission/ThreeSum/LightBandRawAStep.lean) -/

/-! # Append the actual A band of one flagged owner record -/

namespace ThreeSum.LightBandRawAStep

open Light BandCandidateRows BandRawA

set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

def tail (pRow : ℕ) : Stmt :=
  (Stmt.seq (
  .call pRow [(Expr.op Op.add (v 0 ) ( v 10)),(Expr.op Op.add (v 6 ) ( v 9)),(Expr.op Op.add (v 7 ) ( v 9)),(Expr.op Op.add (v 8 ) ( v 9)),v 11,v 5,v 10] 12 ) (
  .set 0 ((Expr.op Op.add (v 9 ) ( v 11)))
))

/-- Sorted A base and length, g, flag, A band, owner, three output bases,
and the previous incidence count. -/
def body (pRow : ℕ) : Stmt :=
  .ite ((Cond.eq (v 3 ) ( k 1)))
    ((Stmt.seq (.set 10 ((Expr.op Op.mul (v 4 ) ( v 2))) ) (Stmt.seq (
      .set 11 ((Expr.op Op.sub (v 1 ) ( v 10))) ) (Stmt.seq (
      .ite ((Cond.lt (v 2 ) ( v 11))) (.set 11 (v 2)) .skip ) (
      tail pRow)))))
    (.set 0 (v 9))

def time (g : ℕ) : ℕ := LightBandRawARow.time g+250

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {src n g owner values owners positions previous capacity : ℕ} {r : Record}

theorem meets {pMain pRow pCopy pFill : ℕ}
    (hmain : P[pMain]?=some (body pRow))
    (hrow : P[pRow]?=some (LightBandRawARow.body pCopy pFill))
    (hcopy : P[pCopy]?=some copyBody) (hfill : P[pFill]?=some fillBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hg : 0 < g)
    (hvalid : r.flag=1 → r.a < BandPartition.size n g)
    (hsrc : src+n ≤ values) (hvalues : values+capacity ≤ owners)
    (howners : owners+capacity ≤ positions) (hspace : positions+capacity ≤ lim.space)
    (hfit : previous+(row n g owner r).length ≤ capacity)
    (hword : ((n+g+owner+10 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pMain d [src,n,g,r.flag,r.a,owner,values,owners,positions,previous] μ (time g)
      (fun result ν => result=((previous+(row n g owner r).length : ℕ) : ℤ) ∧
        (∀ j < (row n g owner r).length,
          ν (values+previous+j)=μ (src+BandPartition.start g r.a+j) ∧
          ν (owners+previous+j)=(owner : ℤ) ∧
          ν (positions+previous+j)=((BandPartition.start g r.a+j : ℕ) : ℤ)) ∧
        LightBandRawARow.KeptOthers μ ν (values+previous) (owners+previous)
          (positions+previous) (row n g owner r).length) := by
  have hnWord : (n : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : n ≤ n+g+owner+10)).trans hword
  have hgWord : (g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : g ≤ n+g+owner+10)).trans hword
  have hoWord : (owner : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : owner ≤ n+g+owner+10)).trans hword
  have hpWord : (previous : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show previous ≤ lim.space by omega)).trans hw
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((r.flag : ℤ)=1) (fun hf => ?_) (fun hf => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hfN : r.flag=1 := by exact_mod_cast hf
    have ha := hvalid hfN
    let s := BandPartition.start g r.a
    have hs : s < n := BandPartition.start_lt hg ha
    have hsWord : (r.a : ℤ)*(g : ℤ) ≤ lim.word := by
      have hh : r.a*g ≤ n := hs.le
      exact (by exact_mod_cast hh : (r.a : ℤ)*(g : ℤ) ≤ (n : ℤ)).trans hnWord
    have hsNonneg : (0 : ℤ) ≤ (r.a : ℤ)*(g : ℤ) := by positivity
    have hlen : (row n g owner r).length=bandLength n g r.a := by rw [row_length,if_pos hfN]
    have hlenG : bandLength n g r.a ≤ g := BandPartition.length_le n g r.a
    have hslen : s+bandLength n g r.a ≤ n := by
      have hstart := BandPartition.start_lt_stop hg ha
      have hstop := BandPartition.stop_le n g r.a
      unfold bandLength
      dsimp [s]
      omega
    have htail (len : ℕ) (he : len=bandLength n g r.a) :
        Ends lim P d (tail pRow)
          ⟨frame [src,n,g,r.flag,r.a,owner,values,owners,positions,previous,s,len],μ⟩
          (LightBandRawARow.time g+100)
          (fun σ => σ.loc 0=((previous+(row n g owner r).length : ℕ) : ℤ) ∧
            (∀ j < (row n g owner r).length,
              σ.mem (values+previous+j)=μ (src+BandPartition.start g r.a+j) ∧
              σ.mem (owners+previous+j)=(owner : ℤ) ∧
              σ.mem (positions+previous+j)=((BandPartition.start g r.a+j : ℕ) : ℤ)) ∧
            LightBandRawARow.KeptOthers μ σ.mem (values+previous) (owners+previous)
              (positions+previous) (row n g owner r).length) := by
      have hlenFit : previous+len ≤ capacity := by rwa [hlen,← he] at hfit
      have hlenLe : len ≤ g := by omega
      have hslen' : s+len ≤ n := by omega
      have hcost : LightBandRawARow.time len ≤ LightBandRawARow.time g := by
        unfold LightBandRawARow.time copyTime fillTime
        omega
      unfold tail
      have hc := LightBandRawARow.meets (d := d+1) (μ := μ)
        (src := src+s) (values := values+previous) (owners := owners+previous)
        (positions := positions+previous) (n := len) (owner := owner) (start := s)
        hrow hcopy hfill hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hc.mono_time hcost) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hc.mono_time hcost) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro unused ν ⟨hout,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (previous+len : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨?_,?_,?_⟩
      · simp [update_frame_setLocal,hlen,← he]
      · simpa only [hlen,← he,s] using hout
      · simpa only [hlen,← he] using hkeep
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (s : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s, BandPartition.start, ]; first | omega | (ring_nf; omega)) | omega | (simp [s, BandPartition.start] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, s, BandPartition.start] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (n-s : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((g : ℤ) < ((n-s : ℕ) : ℤ)) (fun hgmin => ?_) (fun hgmin => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hlenEq : g=bandLength n g r.a := by rw [bandLength_eq_min]; dsimp [s] at hgmin; omega
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      first | refine Ends.pieceThen (htail g hlenEq) ?_ ?_ | refine Ends.pieceLast (htail g hlenEq) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => rintro σ h)
      with_unfolding_none refine Ends.skip ?_
      exact h
    · have hlenEq : n-s=bandLength n g r.a := by rw [bandLength_eq_min]; dsimp [s] at hgmin; omega
      (focus
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      first | refine Ends.pieceThen (htail (n-s) hlenEq) ?_ ?_ | refine Ends.pieceLast (htail (n-s) hlenEq) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => rintro σ h)
      with_unfolding_none refine Ends.skip ?_
      exact h
  · have hfN : r.flag ≠ 1 := by exact_mod_cast hf
    have hlen : (row n g owner r).length=0 := by simp [row,hfN]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (previous : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by rw [hlen]; simp,?_,SameOn.refl⟩
    intro j hj
    rw [hlen] at hj
    omega

end ThreeSum.LightBandRawAStep
end

section
/-! unit: Submission.ThreeSum.LightBandRawA (from Submission/Submission/ThreeSum/LightBandRawA.lean) -/

/-!
# The actual flattened A-incidence catalog

The loop reads each four-cell owner record once. Successful records append
only their actual truncated A band. Parallel value, owner-slot, and sorted
position arrays are packed using capacity g times the owner count.
-/

namespace ThreeSum.LightBandRawA

open Light BandCandidateRows BandRawA

set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

def capacity (N g : ℕ) : ℕ := g*N
def ownerBase (vals N g : ℕ) : ℕ := vals+capacity N g
def positionBase (vals N g : ℕ) : ℕ := ownerBase vals N g+capacity N g
def space (vals N g : ℕ) : ℕ := positionBase vals N g+capacity N g
def word (n g N : ℕ) : ℕ := n+g+N+20
def time (N g : ℕ) : ℕ := N*(LightBandRawAStep.time g+200)+100

/-- Record base/count, sorted A base/length, g, first output address. -/
def body (pStep : ℕ) : Stmt :=
  (Stmt.seq (
  .set 6 ((Expr.op Op.mul (v 4 ) ( v 1))) ) (Stmt.seq (
  .set 7 ((Expr.op Op.add (v 5 ) ( v 6))) ) (Stmt.seq (
  .set 8 ((Expr.op Op.add (v 7 ) ( v 6))) ) (Stmt.seq (
  .set 9 (k 0) ) (Stmt.seq (
  .for 10 (v 1) (
    (Stmt.seq (
    .set 11 (M ((Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (k 4 ) ( v 10)))))) ) (Stmt.seq (
    .set 12 (M ((Expr.op Op.add (Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (k 4 ) ( v 10)) )) ( k 1)))) ) (
    .call pStep [v 2,v 3,v 4,v 11,v 12,v 10,v 5,v 7,v 8,v 9] 9)))) ) (
  .set 0 (v 9)
))))))

def Inv (μ : ℕ → ℤ) (rs : List Record) (f : ℕ → ℤ)
    (records src n g vals i : ℕ) (σ : State) : Prop :=
  ∃ (flag a : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [records,rs.length,src,n,g,vals,capacity rs.length g,
      ownerBase vals rs.length g,positionBase vals rs.length g,count n g rs i,i,flag,a],ν⟩ ∧
    Stored ν vals (ownerBase vals rs.length g) (positionBase vals rs.length g)
      f (firstRows n g rs i) ∧ Kept μ ν vals

structure Procs (P : Program) (pMain : ℕ) where
  pStep : ℕ
  pRow : ℕ
  pCopy : ℕ
  pFill : ℕ
  step : P[pStep]?=some (LightBandRawAStep.body pRow)
  row : P[pRow]?=some (LightBandRawARow.body pCopy pFill)
  copy : P[pCopy]?=some copyBody
  fill : P[pFill]?=some fillBody
  main : P[pMain]?=some (body pStep)

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {records src n g vals : ℕ} {rs : List Record} {f : ℕ → ℤ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hg : 0 < g)
    (hrecords : records+4*rs.length ≤ vals) (hsrc : src+n ≤ vals)
    (hspace : space vals rs.length g ≤ lim.space)
    (hword : (word n g rs.length : ℤ) ≤ lim.word)
    (hvalid : ∀ i < rs.length, (rs.getD i default).flag=1 →
      (rs.getD i default).a < BandPartition.size n g)
    (hrecordRead : Seg μ records (cells rs))
    (hread : ∀ j < n, μ (src+j)=f j) :
    Meets lim P pMain d [records,rs.length,src,n,g,vals] μ (time rs.length g)
      (fun r ν => r=((items n g rs).length : ℤ) ∧
        Stored ν vals (ownerBase vals rs.length g) (positionBase vals rs.length g)
          f (items n g rs) ∧ Kept μ ν vals) := by
  have hspace' : vals+capacity rs.length g+capacity rs.length g+capacity rs.length g ≤ lim.space := hspace
  have hcapWord : (g : ℤ)*(rs.length : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show capacity rs.length g ≤ lim.space by omega) :
      (g : ℤ)*(rs.length : ℤ) ≤ (lim.space : ℤ)).trans hw
  have hcapNonneg : (0 : ℤ) ≤ (g : ℤ)*(rs.length : ℤ) := by positivity
  have hnWord : (n : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega : n ≤ word n g rs.length)).trans hword
  have hgWord : (g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega : g ≤ word n g rs.length)).trans hword
  have hNWord : (rs.length : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega : rs.length ≤ word n g rs.length)).trans hword
  have howner : ownerBase vals rs.length g+capacity rs.length g=positionBase vals rs.length g := rfl
  have hvalues : vals+capacity rs.length g=ownerBase vals rs.length g := rfl
  have hposition : positionBase vals rs.length g+capacity rs.length g ≤ lim.space := hspace
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (capacity rs.length g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, capacity, ]; first | omega | (ring_nf; omega)) | omega | (simp [capacity] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, capacity] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (ownerBase vals rs.length g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ownerBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [ownerBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ownerBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (positionBase vals rs.length g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, positionBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [positionBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, positionBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := rs.length*(LightBandRawAStep.time g+200)+6)
    (Q := Inv μ rs f records src n g vals rs.length)
    (Inv μ rs f records src n g vals) rs.length
    (LightBandRawAStep.time g+192) ?start ?round ?done ?bound) ?finish
  case start =>
    refine ⟨0,0,μ,?_,Stored.empty _ _ _ _ _,SameOn.refl⟩
    simp only [count_zero]
    simp [update_frame_setLocal]
    exact (frame_append_zeros [records,rs.length,src,n,g,vals,capacity rs.length g,
      ownerBase vals rs.length g,positionBase vals rs.length g,0,0] 2).symm
  case round =>
    rintro i _ hi _ ⟨flag,a,ν,rfl,stored,kept⟩
    have hnext : count n g rs (i+1) ≤ capacity rs.length g := by
      have hb := count_bound n g rs (i+1)
      have hm := Nat.mul_le_mul_left g (show i+1 ≤ rs.length by omega)
      exact hb.trans hm
    have hfit : count n g rs i+(BandRawA.row n g i (rs.getD i default)).length ≤ capacity rs.length g := by
      rwa [count_succ] at hnext
    have hstored : Seg ν records (cells rs) :=
      hrecordRead.of_kept kept (by simpa only [cells_length] using hrecords)
    have hfields := record_fields (seg_record hstored hi)
    have hflag := hfields.1
    have hA := hfields.2.1
    have hstepWord : ((n+g+i+10 : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (by unfold word; omega : n+g+i+10 ≤ word n g rs.length)).trans hword
    have hflagAddr : ((records : ℤ)+4*(i : ℤ)).toNat=records+4*i := by omega
    have hAAddr : ((records : ℤ)+4*(i : ℤ)+1).toNat=records+4*i+1 := by omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((rs.getD i default).flag : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hflagAddr, hflag, ]; first | omega | (ring_nf; omega)) | omega | (simp [hflagAddr, hflag] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hflagAddr, hflag] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((rs.getD i default).a : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hAAddr, hA, ]; first | omega | (ring_nf; omega)) | omega | (simp [hAAddr, hA] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hAAddr, hA] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hc := LightBandRawAStep.meets (d := d+1) (μ := ν)
      (src := src) (n := n) (g := g) (owner := i) (r := rs.getD i default)
      (values := vals) (owners := ownerBase vals rs.length g)
      (positions := positionBase vals rs.length g) (previous := count n g rs i)
      (capacity := capacity rs.length g) S.step S.row S.copy S.fill hw (by omega) hg
      (hvalid i hi) hsrc hvalues.le howner.le hposition hfit hstepWord
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hresult,hout,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    have hresult' : result=(count n g rs (i+1) : ℤ) := by
      simpa only [count_succ] using hresult
    have hold : Stored ν₁ vals (ownerBase vals rs.length g) (positionBase vals rs.length g)
        f (firstRows n g rs i) :=
      stored.keep_before_append hkeep hvalues.le howner.le hfit
    have hrowStored : Stored ν₁ (vals+count n g rs i)
        (ownerBase vals rs.length g+count n g rs i)
        (positionBase vals rs.length g+count n g rs i) f (BandRawA.row n g i (rs.getD i default)) := by
      apply row_stored
      intro j hj
      have hp := row_position_lt hj
      refine ⟨?_,(hout j hj).2.1,(hout j hj).2.2⟩
      rw [(hout j hj).1,kept _ (by omega)]
      simpa only [Nat.add_assoc] using hread _ hp
    refine ⟨by simp,(rs.getD i default).flag,(rs.getD i default).a,ν₁,?_,?_,?_⟩
    · simp [update_frame_setLocal,hresult']
    · rw [firstRows_succ]
      exact hold.append hrowStored
    · intro addr ha
      rw [hkeep addr ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩,kept addr ha]
  case done =>
    rintro _ _ ⟨flag,a,ν,rfl,stored,kept⟩
    exact ⟨flag,a,ν,rfl,stored,kept⟩
  case bound =>
    rintro i _ _ _ ⟨flag,a,ν,rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case finish =>
    rintro _ ⟨flag,a,ν,rfl,stored,kept⟩
    have hc := count_bound n g rs rs.length
    have hcWord : (count n g rs rs.length : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (show count n g rs rs.length ≤ lim.space by
        change count n g rs rs.length ≤ capacity rs.length g at hc
        omega)).trans hw
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count n g rs rs.length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,stored,kept⟩

def program : Program :=
  [body 1,LightBandRawAStep.body 2,LightBandRawARow.body 3 4,copyBody,fillBody]

def programProcs : Procs program 0 := ⟨1,2,3,4,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hg : 0 < g)
    (hrecords : records+4*rs.length ≤ vals) (hsrc : src+n ≤ vals)
    (hspace : space vals rs.length g ≤ lim.space)
    (hword : (word n g rs.length : ℤ) ≤ lim.word)
    (hvalid : ∀ i < rs.length, (rs.getD i default).flag=1 →
      (rs.getD i default).a < BandPartition.size n g)
    (hrecordRead : Seg μ records (cells rs))
    (hread : ∀ j < n, μ (src+j)=f j) :
    Meets lim program 0 d [records,rs.length,src,n,g,vals] μ (time rs.length g)
      (fun r ν => r=((items n g rs).length : ℤ) ∧
        Stored ν vals (ownerBase vals rs.length g) (positionBase vals rs.length g)
          f (items n g rs) ∧ Kept μ ν vals) :=
  programProcs.meets hw hd hg hrecords hsrc hspace hword hvalid hrecordRead hread

/-- The physical candidate list supplies every successful A-index validity
fact required by the actual incidence loop. -/
theorem Procs.meets_candidates {pMain : ℕ} (S : Procs P pMain)
    (A B C : BandEnumeration.Family) (hA : A.size=BandPartition.size n g)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hg : 0 < g)
    (hrecords : records+4*(BandCandidateRows.records A B C).length ≤ vals)
    (hsrc : src+n ≤ vals)
    (hspace : space vals (BandCandidateRows.records A B C).length g ≤ lim.space)
    (hword : (word n g (BandCandidateRows.records A B C).length : ℤ) ≤ lim.word)
    (hrecordRead : Seg μ records (cells (BandCandidateRows.records A B C)))
    (hread : ∀ j < n, μ (src+j)=f j) :
    Meets lim P pMain d [records,(BandCandidateRows.records A B C).length,src,n,g,vals]
      μ (time (BandCandidateRows.records A B C).length g)
      (fun r ν => r=((items n g (BandCandidateRows.records A B C)).length : ℤ) ∧
        Stored ν vals (ownerBase vals (BandCandidateRows.records A B C).length g)
          (positionBase vals (BandCandidateRows.records A B C).length g)
          f (items n g (BandCandidateRows.records A B C)) ∧ Kept μ ν vals) := by
  apply S.meets hw hd hg hrecords hsrc hspace hword _ hrecordRead hread
  intro i hi hf
  simpa only [hA] using (getD_sound hi hf).1

theorem time_bound (N g : ℕ) : time N g ≤ 1000*(N+1)*(g+1) := by
  unfold time LightBandRawAStep.time LightBandRawARow.time copyTime fillTime
  nlinarith

end ThreeSum.LightBandRawA
end

section
/-! unit: Submission.ThreeSum.LightBandRawACatalog (from Submission/Submission/ThreeSum/LightBandRawACatalog.lean) -/

/-!
# Read the retained headers, build owner records, and extract A incidences

The fixed program reads the actual sorted-A length and all three actual
band counts from the retained headers. It constructs the exact physical
BC, AB, AC records, then copies their flagged A bands into the three packed
value/owner/position arrays. No supplied enumeration or hidden input list
is used by either machine loop.
-/

namespace ThreeSum.LightBandRawACatalog

open Light BandEnumeration BandCandidateRows BandRawA

set_option maxHeartbeats 2100000
set_option maxRecDepth 8000

/-- Tables, record output, sorted A, A/B/C headers, g, value output. -/
def body (pCandidates pRaw : ℕ) : Stmt :=
  (Stmt.seq (
  .set 8 (M (v 3)) ) (Stmt.seq (
  .set 9 (M ((Expr.op Op.add (v 3 ) ( k 1)))) ) (Stmt.seq (
  .set 10 (M ((Expr.op Op.add (v 4 ) ( k 1)))) ) (Stmt.seq (
  .set 11 (M ((Expr.op Op.add (v 5 ) ( k 1)))) ) (Stmt.seq (
  .call pCandidates [v 0,v 1,v 9,v 10,v 11] 12 ) (
  .call pRaw [v 1,v 12,v 2,v 8,v 6,v 7] 0
))))))

def time (a b c g : ℕ) : ℕ :=
  LightBandCandidates.time a b c+LightBandRawA.time (LightBandEnumeration.count a b c) g+300

def word (n a b c g : ℕ) : ℕ :=
  LightBandCandidates.word a b c+LightBandRawA.word n g (LightBandEnumeration.count a b c)+20

def space (vals a b c g : ℕ) : ℕ :=
  LightBandRawA.space vals (LightBandEnumeration.count a b c) g

structure Procs (P : Program) (pMain : ℕ) where
  pCandidates : ℕ
  pRaw : ℕ
  candidates : LightBandCandidates.Procs P pCandidates
  raw : LightBandRawA.Procs P pRaw
  main : P[pMain]?=some (body pCandidates pRaw)

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {tables rec src headerA headerB headerC nA nB nC g vals : ℕ} {f : ℕ → ℤ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain) (A B C : Family)
    (hA : A.size=BandPartition.size nA g)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+3 < lim.depth) (hg : 0 < g)
    (htable : tables+LightBandEnumeration.count A.size B.size C.size ≤ rec)
    (hsrc : src+nA ≤ rec) (hheadA : headerA+2 ≤ rec)
    (hheadB : headerB+2 ≤ rec) (hheadC : headerC+2 ≤ rec)
    (hrec : rec+4*LightBandEnumeration.count A.size B.size C.size ≤ vals)
    (hspace : space vals A.size B.size C.size g ≤ lim.space)
    (hword : (word nA A.size B.size C.size g : ℤ) ≤ lim.word)
    (hheaderA : LightHeaderBands.At μ headerA nA A)
    (hheaderB : LightHeaderBands.At μ headerB nB B)
    (hheaderC : LightHeaderBands.At μ headerC nC C)
    (htables : LightBandEnumeration.Tables μ tables A B C)
    (hread : ∀ j < nA, μ (src+j)=f j) :
    Meets lim P pMain d [tables,rec,src,headerA,headerB,headerC,g,vals]
      μ (time A.size B.size C.size g)
      (fun r ν => r=((items nA g (records A B C)).length : ℤ) ∧
        Seg ν rec (cells (records A B C)) ∧
        Stored ν vals (LightBandRawA.ownerBase vals (LightBandEnumeration.count A.size B.size C.size) g)
          (LightBandRawA.positionBase vals (LightBandEnumeration.count A.size B.size C.size) g)
          f (items nA g (records A B C)) ∧ Kept μ ν rec) := by
  have hvals : vals ≤ lim.space := by
    unfold space LightBandRawA.space LightBandRawA.positionBase LightBandRawA.ownerBase at hspace
    omega
  have hcandidateSpace : LightBandCandidates.space rec A.size B.size C.size ≤ lim.space := by
    unfold LightBandCandidates.space
    omega
  have hcandidateWord : (LightBandCandidates.word A.size B.size C.size : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega :
      LightBandCandidates.word A.size B.size C.size ≤ word nA A.size B.size C.size g)).trans hword
  have hrawWord : (LightBandRawA.word nA g (LightBandEnumeration.count A.size B.size C.size) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega :
      LightBandRawA.word nA g (LightBandEnumeration.count A.size B.size C.size) ≤
        word nA A.size B.size C.size g)).trans hword
  have h1Word : (1 : ℤ) ≤ lim.word := by
    have hh : 1 ≤ word nA A.size B.size C.size g := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hnRead := hheaderA.1
  have haRead := hheaderA.2.1
  have hbRead := hheaderB.2.1
  have hcRead := hheaderC.2.1
  have haAddr : ((headerA : ℤ)+1).toNat=headerA+1 := by omega
  have hbAddr : ((headerB : ℤ)+1).toNat=headerB+1 := by omega
  have hcAddr : ((headerC : ℤ)+1).toNat=headerC+1 := by omega
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (nA : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hnRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hnRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hnRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (A.size : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haAddr, haRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [haAddr, haRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, haAddr, haRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (B.size : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbAddr, hbRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbAddr, hbRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbAddr, hbRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (C.size : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcAddr, hcRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcAddr, hcRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcAddr, hcRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.candidates.meets (d := d+1) A B C hw (by omega) htable hcandidateSpace hcandidateWord htables) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.candidates.meets (d := d+1) A B C hw (by omega) htable hcandidateSpace hcandidateWord htables) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro countResult ν₁ ⟨hcount,hrecords,hkeepCandidates⟩; try with_unfolding_none refine Ends.skip ?_))
  have hsource : ∀ j < nA, ν₁ (src+j)=f j := by
    intro j hj
    rw [hkeepCandidates _ (Or.inl (by omega))]
    exact hread j hj
  have hraw := S.raw.meets_candidates (d := d+1) (records := rec) (src := src)
    (vals := vals) (n := nA) (g := g) (f := f) A B C hA hw (by omega) hg
    (by simpa only [records_length] using hrec) (by omega)
    (by simpa only [records_length,space] using hspace)
    (by simpa only [records_length] using hrawWord) hrecords hsource
  have hraw' : Meets lim P S.pRaw (d+1)
      [rec,LightBandEnumeration.count A.size B.size C.size,src,nA,g,vals] ν₁
      (LightBandRawA.time (LightBandEnumeration.count A.size B.size C.size) g)
      (fun r ν => r=((items nA g (records A B C)).length : ℤ) ∧
        Stored ν vals (LightBandRawA.ownerBase vals (LightBandEnumeration.count A.size B.size C.size) g)
          (LightBandRawA.positionBase vals (LightBandEnumeration.count A.size B.size C.size) g)
          f (items nA g (records A B C)) ∧ Kept ν₁ ν vals) := by
    simpa only [records_length] using hraw
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hraw' _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hraw' ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount] <;> omega)
      on_goal -1 => (rintro result ν₂ ⟨hresult,hstored,hkeepRaw⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hresult,?_,hstored,?_⟩
  · exact hrecords.of_kept hkeepRaw (by simpa only [cells_length,records_length] using hrec)
  · intro addr ha
    change ν₂ addr=μ addr
    rw [hkeepRaw addr (by omega),hkeepCandidates addr (Or.inl ha)]

def program : Program :=
  [body 1 11,
    LightBandCandidates.body 2 5 8,
    LightBandCandidatesTable.body 3,LightBandCandidatesRow.body 4,LightBandCandidatesCell.body .bc,
    LightBandCandidatesTable.body 6,LightBandCandidatesRow.body 7,LightBandCandidatesCell.body .ab,
    LightBandCandidatesTable.body 9,LightBandCandidatesRow.body 10,LightBandCandidatesCell.body .ac,
    LightBandRawA.body 12,LightBandRawAStep.body 13,LightBandRawARow.body 14 15,copyBody,fillBody]

def programProcs : Procs program 0 where
  pCandidates := 1
  pRaw := 11
  candidates := ⟨2,5,8,3,6,9,4,7,10,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  raw := ⟨12,13,14,15,rfl,rfl,rfl,rfl,rfl⟩
  main := rfl

theorem program_meets (A B C : Family) (hA : A.size=BandPartition.size nA g)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+3 < lim.depth) (hg : 0 < g)
    (htable : tables+LightBandEnumeration.count A.size B.size C.size ≤ rec)
    (hsrc : src+nA ≤ rec) (hheadA : headerA+2 ≤ rec)
    (hheadB : headerB+2 ≤ rec) (hheadC : headerC+2 ≤ rec)
    (hrec : rec+4*LightBandEnumeration.count A.size B.size C.size ≤ vals)
    (hspace : space vals A.size B.size C.size g ≤ lim.space)
    (hword : (word nA A.size B.size C.size g : ℤ) ≤ lim.word)
    (hheaderA : LightHeaderBands.At μ headerA nA A)
    (hheaderB : LightHeaderBands.At μ headerB nB B)
    (hheaderC : LightHeaderBands.At μ headerC nC C)
    (htables : LightBandEnumeration.Tables μ tables A B C)
    (hread : ∀ j < nA, μ (src+j)=f j) :
    Meets lim program 0 d [tables,rec,src,headerA,headerB,headerC,g,vals]
      μ (time A.size B.size C.size g)
      (fun r ν => r=((items nA g (records A B C)).length : ℤ) ∧
        Seg ν rec (cells (records A B C)) ∧
        Stored ν vals (LightBandRawA.ownerBase vals (LightBandEnumeration.count A.size B.size C.size) g)
          (LightBandRawA.positionBase vals (LightBandEnumeration.count A.size B.size C.size) g)
          f (items nA g (records A B C)) ∧ Kept μ ν rec) :=
  programProcs.meets A B C hA hw hd hg htable hsrc hheadA hheadB hheadC hrec hspace hword
    hheaderA hheaderB hheaderC htables hread

theorem time_bound (a b c g : ℕ) :
    time a b c g ≤ 3000*(LightBandEnumeration.count a b c+a+b+c+1)*(g+1) := by
  have hc := LightBandCandidates.time_bound a b c
  have hr := LightBandRawA.time_bound (LightBandEnumeration.count a b c) g
  unfold time
  nlinarith

end ThreeSum.LightBandRawACatalog
end

section
/-! unit: Submission.ThreeSum.LightBandRawAColor (from Submission/Submission/ThreeSum/LightBandRawAColor.lean) -/

/-!
# Original input to the retained owner and A-incidence catalog

The selected index coloring, class extraction, normalization, endpoint
construction, three rectangular owner tables, four-cell owner records, and
packed A-incidence rows are all executed by this fixed program. The rows
retain physical owner identities and sorted-array coordinates. Membership
in the original color classes is retained separately by `Represents`.
-/

namespace ThreeSum.LightBandRawAColor

open Light BandPartition BandCandidateRows BandRawA ColorClassLists

set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

/-- The existing color/band arguments, followed by records and incidence
value destinations. -/
def body (pColor pCatalog : ℕ) : Stmt :=
  (Stmt.seq (
  .call pColor [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,
    v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20] 23 ) (
  .call pCatalog [v 20,v 21,v 14,v 15,v 17,v 19,v 13,v 22] 0
))

def catalogTime (n g : ℕ) : ℕ :=
  3000*(ColorBandBounds.count n g+3*size n g+1)*(g+1)

def time (W n g : ℕ) : ℕ := LightColorBands.time W n g+catalogTime n g+300

def space (work vals W n g : ℕ) : ℕ :=
  max (LightColorBands.space work W n g)
    (LightBandRawA.space vals (ColorBandBounds.count n g) g)

def word (W n g U : ℕ) : ℕ :=
  LightColorBands.word W n g U+
    LightBandRawACatalog.word n (size n g) (size n g) (size n g) g

def depth (W n g : ℕ) : ℕ := LightColorBands.depth W n g+5

def Output (μ : ℕ → ℤ) (av ae bv be cv ce tables rec vals g : ℕ) (hg : 0 < g)
    (originalA originalB originalC : List ℤ) (r : ℤ) : Prop :=
  ∃ (A : List ℤ) (hsA : A.Pairwise (· < ·))
    (B : List ℤ) (hsB : B.Pairwise (· < ·))
    (C : List ℤ) (hsC : C.Pairwise (· < ·)),
    let rs := sortedRecords A B C g hg hsA hsB hsC
    r = ((items A.length g rs).length : ℤ) ∧
      LightBandPreprocessing.Represents μ av ae g hg originalA A hsA ∧
      LightBandPreprocessing.Represents μ bv be g hg originalB B hsB ∧
      LightBandPreprocessing.Represents μ cv ce g hg originalC C hsC ∧
      LightBandEnumeration.Tables μ tables
        (family (fun i => A.getD i 0) A.length g hg (LightSortedBands.getD_strict hsA))
        (family (fun i => B.getD i 0) B.length g hg (LightSortedBands.getD_strict hsB))
        (family (fun i => C.getD i 0) C.length g hg (LightSortedBands.getD_strict hsC)) ∧
      Seg μ rec (cells rs) ∧
      Stored μ vals (LightBandRawA.ownerBase vals rs.length g)
        (LightBandRawA.positionBase vals rs.length g)
        (fun i => A.getD i 0) (items A.length g rs)

theorem tables_keep {μ ν : ℕ → ℤ} {tables bound : ℕ} {A B C : BandEnumeration.Family}
    (ht : LightBandEnumeration.Tables μ tables A B C) (hk : Kept μ ν bound)
    (hb : tables+LightBandEnumeration.count A.size B.size C.size ≤ bound) :
    LightBandEnumeration.Tables ν tables A B C := by
  unfold LightBandEnumeration.count at hb
  refine ⟨?_,?_,?_⟩
  · intro j hj k hk'
    have hindex := index_lt hj hk'
    rw [hk _ (by omega)]
    exact ht.1 j hj k hk'
  · intro i hi j hj
    have hindex := index_lt hi hj
    rw [hk _ (by omega)]
    exact ht.2.1 i hi j hj
  · intro i hi k hk'
    have hindex := index_lt hi hk'
    rw [hk _ (by omega)]
    exact ht.2.2 i hi k hk'

structure Procs (P : Program) (pMain : ℕ) where
  pColor : ℕ
  pCatalog : ℕ
  color : LightColorBands.Procs P pColor
  catalog : LightBandRawACatalog.Procs P pCatalog
  main : P[pMain]? = some (body pColor pCatalog)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets
    {pMain src n W colors dst0 dst1 dst2 g av ae bv be cv ce work rec vals U : ℕ}
    {μ : ℕ → ℤ} (R : Procs P pMain) (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ 2^W) (hg : 0 < g)
    (hsrc : src+n ≤ colors) (hcolors : colors+n ≤ dst0)
    (h0 : dst0+n+1 ≤ dst1) (h1 : dst1+n+1 ≤ dst2) (h2 : dst2+n+1 ≤ av)
    (hav : av+n ≤ ae) (hae : ae+2+2*n ≤ bv)
    (hbv : bv+n ≤ be) (hbe : be+2+2*n ≤ cv)
    (hcv : cv+n ≤ ce) (hce : ce+2+2*n ≤ work)
    (htable : work+ColorBandBounds.count n g ≤ rec)
    (hrec : rec+4*ColorBandBounds.count n g ≤ vals)
    (hspace : space work vals W n g ≤ lim.space)
    (hword : (word W n g U : ℤ) ≤ lim.word) (hd : d+depth W n g ≤ lim.depth)
    (hread : Seg μ src (List.ofFn x)) (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,n,W,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,
      colors,dst0,dst1,dst2,g,av,ae,bv,be,cv,ce,work,rec,vals] μ (time W n g)
      (fun r ν => Output ν av ae bv be cv ce work rec vals g hg
        (classList p x 0 1) (classList p x 1 1) (classList p x 2 (-1)) r ∧
          Kept μ ν colors) := by
  have hcSpace := (Nat.le_max_left (LightColorBands.space work W n g)
    (LightBandRawA.space vals (ColorBandBounds.count n g) g)).trans hspace
  have hrSpace := (Nat.le_max_right (LightColorBands.space work W n g)
    (LightBandRawA.space vals (ColorBandBounds.count n g) g)).trans hspace
  have hcWord : (LightColorBands.word W n g U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show LightColorBands.word W n g U ≤ word W n g U by
      unfold word; omega)).trans hword
  have hcDepth : d+1+LightColorBands.depth W n g ≤ lim.depth := by
    unfold depth at hd; omega
  have hrDepth : d+1+3 < lim.depth := by unfold depth at hd; omega
  have len0 := length_classList_le p x 0 1
  have len1 := length_classList_le p x 1 1
  have len2 := length_classList_le p x 2 (-1)
  apply Meets.of_body R.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((R.color.meets (d := d+1) p x hw hn hg hsrc hcolors h0 h1 h2 hav hae hbv hbe hcv hce hcSpace hcWord hcDepth hread hbound) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (R.color.meets (d := d+1) p x hw hn hg hsrc hcolors h0 h1 h2 hav hae hbv hbe hcv hce hcSpace hcWord hcDepth hread hbound) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro colorResult ν₁ ⟨hout,hkeepColor⟩; try with_unfolding_none refine Ends.skip ?_))
  obtain ⟨A,hsA,B,hsB,C,hsC,hcolorResult,hrepA,hrepB,hrepC,htables⟩ := hout
  let aFamily := family (fun i => A.getD i 0) A.length g hg (LightSortedBands.getD_strict hsA)
  let bFamily := family (fun i => B.getD i 0) B.length g hg (LightSortedBands.getD_strict hsB)
  let cFamily := family (fun i => C.getD i 0) C.length g hg (LightSortedBands.getD_strict hsC)
  have hnA : A.length ≤ n := hrepA.2.1.trans len0
  have hnB : B.length ≤ n := hrepB.2.1.trans len1
  have hnC : C.length ≤ n := hrepC.2.1.trans len2
  have ha : aFamily.size ≤ size n g := size_mono hnA
  have hb : bFamily.size ≤ size n g := size_mono hnB
  have hc : cFamily.size ≤ size n g := size_mono hnC
  have hcount : LightBandEnumeration.count aFamily.size bFamily.size cFamily.size ≤
      ColorBandBounds.count n g := by
    have hh := LightBandEnumeration.count_mono ha hb hc
    have heq : LightBandEnumeration.count (size n g) (size n g) (size n g) =
        ColorBandBounds.count n g := by unfold LightBandEnumeration.count ColorBandBounds.count; ring
    rwa [heq] at hh
  have hcatSpace : LightBandRawACatalog.space vals aFamily.size bFamily.size cFamily.size g ≤
      lim.space := by
    have hm := Nat.mul_le_mul_left g hcount
    unfold LightBandRawACatalog.space LightBandRawA.space LightBandRawA.positionBase
      LightBandRawA.ownerBase LightBandRawA.capacity at hrSpace ⊢
    omega
  have hcatWord : (LightBandRawACatalog.word A.length aFamily.size bFamily.size cFamily.size g : ℤ) ≤
      lim.word := by
    have hh := LightBandEnumeration.count_mono ha hb hc
    apply (Int.ofNat_le.mpr (show LightBandRawACatalog.word A.length aFamily.size bFamily.size
        cFamily.size g ≤ word W n g U by
      unfold word LightBandRawACatalog.word LightBandCandidates.word LightBandRawA.word
      omega)).trans hword
  have hcatTime : LightBandRawACatalog.time aFamily.size bFamily.size cFamily.size g ≤
      catalogTime n g := by
    apply (LightBandRawACatalog.time_bound _ _ _ _).trans
    unfold catalogTime
    exact Nat.mul_le_mul_right (g+1) (Nat.mul_le_mul_left 3000 (by omega))
  have hsource : ∀ j < A.length, ν₁ (av+j)=A.getD j 0 := by
    intro j hj
    exact hrepA.1.getD hj 0
  have hcat := R.catalog.meets (d := d+1) (tables := work) (rec := rec) (src := av)
    (headerA := ae) (headerB := be) (headerC := ce) (vals := vals)
    aFamily bFamily cFamily rfl hw hrDepth hg (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hcatSpace hcatWord
    hrepA.2.2.2 hrepB.2.2.2 hrepC.2.2.2 htables hsource
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hcat.mono_time hcatTime) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hcat.mono_time hcatTime) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ν₂ ⟨hresult,hrecords,hstored,hkeepCatalog⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨⟨A,hsA,B,hsB,C,hsC,hresult,
    hrepA.keep hkeepCatalog (by omega) (by omega),
    hrepB.keep hkeepCatalog (by omega) (by omega),
    hrepC.keep hkeepCatalog (by omega) (by omega),
    tables_keep (A := aFamily) (B := bFamily) (C := cFamily)
      htables hkeepCatalog (by omega),hrecords,?_⟩,?_⟩
  · simpa only [sortedRecords,records_length] using hstored
  · intro a ha'
    change ν₂ a=μ a
    exact (hkeepCatalog a (by omega)).trans (hkeepColor a ha')

/-- The verified color/band prefix retains its original procedure indices. -/
def program : Program := LightColorBands.program ++
  [LightBandRawACatalog.body 28 38,
    LightBandCandidates.body 29 32 35,
    LightBandCandidatesTable.body 30,LightBandCandidatesRow.body 31,LightBandCandidatesCell.body .bc,
    LightBandCandidatesTable.body 33,LightBandCandidatesRow.body 34,LightBandCandidatesCell.body .ab,
    LightBandCandidatesTable.body 36,LightBandCandidatesRow.body 37,LightBandCandidatesCell.body .ac,
    LightBandRawA.body 39,LightBandRawAStep.body 40,LightBandRawARow.body 41 42,copyBody,fillBody,
    body 20 27]

def programProcs : Procs program 43 where
  pColor := 20
  pCatalog := 27
  color := {
    pClasses := 21
    pBands := 0
    classes := ⟨22,23,24,25,26,rfl,rfl,rfl,rfl,rfl,rfl⟩
    bands := {
      pPrepare := 1
      pEnumerate := 12
      prepare := ⟨2,8,9,10,11,⟨3,4,5,6,7,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
      enumerate := ⟨13,⟨14,15,16,17,18,19,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      main := rfl }
    main := rfl }
  catalog := {
    pCandidates := 28
    pRaw := 38
    candidates := ⟨29,32,35,30,33,36,31,34,37,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    raw := ⟨39,40,41,42,rfl,rfl,rfl,rfl,rfl⟩
    main := rfl }
  main := rfl

theorem program_length : program.length=44 := rfl

theorem program_meets
    {src n W colors dst0 dst1 dst2 g av ae bv be cv ce work rec vals U : ℕ}
    {μ : ℕ → ℤ} (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ 2^W) (hg : 0 < g)
    (hsrc : src+n ≤ colors) (hcolors : colors+n ≤ dst0)
    (h0 : dst0+n+1 ≤ dst1) (h1 : dst1+n+1 ≤ dst2) (h2 : dst2+n+1 ≤ av)
    (hav : av+n ≤ ae) (hae : ae+2+2*n ≤ bv)
    (hbv : bv+n ≤ be) (hbe : be+2+2*n ≤ cv)
    (hcv : cv+n ≤ ce) (hce : ce+2+2*n ≤ work)
    (htable : work+ColorBandBounds.count n g ≤ rec)
    (hrec : rec+4*ColorBandBounds.count n g ≤ vals)
    (hspace : space work vals W n g ≤ lim.space)
    (hword : (word W n g U : ℤ) ≤ lim.word) (hd : d+depth W n g ≤ lim.depth)
    (hread : Seg μ src (List.ofFn x)) (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim program 43 d [src,n,W,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,
      colors,dst0,dst1,dst2,g,av,ae,bv,be,cv,ce,work,rec,vals] μ (time W n g)
      (fun r ν => Output ν av ae bv be cv ce work rec vals g hg
        (classList p x 0 1) (classList p x 1 1) (classList p x 2 (-1)) r ∧
          Kept μ ν colors) :=
  programProcs.meets p x hw hn hg hsrc hcolors h0 h1 h2 hav hae hbv hbe hcv hce htable
    hrec hspace hword hd hread hbound

theorem time_bound (W n g : ℕ) :
    time W n g ≤ 1200*(W+1)*(n+1)+ColorBandBounds.time n g+catalogTime n g+600 := by
  have h := LightColorBands.time_bound W n g
  unfold time
  omega

end ThreeSum.LightBandRawAColor
end

section
/-! unit: Submission.ThreeSum.LightSourceBucketOriginal (from Submission/Submission/ThreeSum/LightSourceBucketOriginal.lean) -/

/-!
# Original signed inputs to retained histograms and exact index buckets

The actual code/histogram constructor runs once, followed by linear prefix
and scatter passes. Both source transforms and terminal Cartesian reporting
reuse these same counts and original-index fibers.
-/

namespace ThreeSum.LightSourceBucketOriginal

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def body (pSource pBuckets : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSource [v 0,v 5,v 1,v 2,v 3,v 6,v 10,v 4] 11 ) (
  .call pBuckets [v 6,v 5,v 7,v 8,v 9,v 1,v 3] 11
))

def time (N p m U D : ℕ) : ℕ :=
  LightSourceHistogram.time N p m U D+LightSourceBucketFromHistogram.time N m+50

structure Procs (P : Program) (pMain : ℕ) where
  pSource : ℕ
  pBuckets : ℕ
  sourceProcs : LightSourceHistogram.Procs P pSource
  buckets : LightSourceBucketFromHistogram.Procs P pBuckets
  main : P[pMain]? = some (body pSource pBuckets)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {src N p m hist codes offsets cursor flat work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hp : 0 < p) (hm : 0 < m)
    (hsrc : src+N ≤ hist) (hhist : hist+m ≤ codes) (hcodes : codes+N ≤ offsets)
    (hoffsets : offsets+m+1 ≤ cursor) (hcursor : cursor+m ≤ flat) (hflat : flat+N ≤ work)
    (hspace : LightSourceResidues.space work p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ))
    (hword : (LightSourceResidues.word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ)) :
    Meets lim P pMain d
      [(src : ℤ),(N : ℤ),(p : ℤ),(m : ℤ),shift,(hist : ℤ),(codes : ℤ),
        (offsets : ℤ),(cursor : ℤ),(flat : ℤ),(work : ℤ)]
      μ (time N p m U D) (fun _ ν =>
        Stored ν (fun i => LightSourceResidues.key p m shift (μ (src+i))) N m offsets flat ∧
        (∀ r < m, ν (hist+r) = (count
          (fun i => LightSourceResidues.key p m shift (μ (src+i))) r N : ℤ)) ∧
        (∀ i < N, ν (codes+i) = (LightSourceResidues.key p m shift (μ (src+i)) : ℤ)) ∧
        Kept μ ν hist) := by
  have hwork : work ≤ lim.space := by
    unfold LightSourceResidues.space at hspace
    omega
  apply Meets.of_body C.main
  unfold body time
  have hs := C.sourceProcs.meets (d := d+1) (μ := μ) (src := src) (hist := hist)
    (n := N) (p := p) (m := m) (codes := codes) (work := work) (U := U) (D := D)
    (shift := shift) hw (by omega) hp hm (by omega) hhist (by omega) hspace hshift hword hvalues
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceHistogram.time, LightSourceResidues.time, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceHistogram.time, LightSourceResidues.time, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceHistogram.time, LightSourceResidues.time, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨keys,counts,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hb := C.buckets.meets (d := d+1) (μ := ν₁) (keys := codes) (hist := hist)
    (offsets := offsets) (cursor := cursor) (flat := flat) (N := N) (M := m)
    (fun i => LightSourceResidues.key p m shift (μ (src+i))) hw (by omega) hcodes (by omega)
    hoffsets hcursor (by omega) (fun i _ => LightSourceResidues.key_lt hm shift (μ (src+i)))
    keys counts
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hb ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceHistogram.time, LightSourceResidues.time, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceHistogram.time, LightSourceResidues.time, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceHistogram.time, LightSourceResidues.time, LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time, LightSourceBucketScatter.time] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨stored,kept₂,_⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨stored,?_,?_,?_⟩
  · intro r hr
    exact (kept₂ _ (by omega)).trans (counts r hr)
  · intro i hi
    exact (kept₂ _ (by omega)).trans (keys i hi)
  · intro a ha
    exact (kept₂ a (by omega)).trans (kept₁ a ⟨by omega,Or.inl ha⟩)

def program : Program :=
  [body 1 6,LightSourceHistogram.body 2 4,LightSourceResidues.body 3,emodBody,
    histogramBody 5,fillBody,LightSourceBucketFromHistogram.body 7 8,
    LightSourceBucketOffsets.body,LightSourceBucketScatter.body]

def programProcs : Procs program 0 :=
  ⟨1,6,⟨2,3,4,5,rfl,rfl,rfl,rfl,rfl⟩,⟨7,8,rfl,rfl,rfl⟩,rfl⟩

theorem program_length : program.length = 9 := rfl

theorem time_bound (N p m U D : ℕ) :
    time N p m U D ≤ 498*N*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+233*m+333 := by
  have hh := LightSourceHistogram.time_bound N p m U D
  have hb := LightSourceBucketFromHistogram.time_bound N m
  unfold time
  nlinarith

end ThreeSum.LightSourceBucketOriginal
end

section
/-! unit: Submission.ThreeSum.SourceBandLayout (from Submission/Submission/ThreeSum/SourceBandLayout.lean) -/

/-! # Packed original-band histograms and exact physical residue fibers -/

namespace ThreeSum.SourceBandLayout

open BandPartition LightHistogram SourceBuckets

def cap (n g : ℕ) : ℕ := min n g
def len (n g i : ℕ) : ℕ := stop n g i-start g i
def stride (n g m : ℕ) : ℕ := 3*m+1+2*cap n g
def data (base n g : ℕ) : ℕ := base+6*size n g
def hist (base n g m i : ℕ) : ℕ := data base n g+i*stride n g m
def codes (base n g m i : ℕ) : ℕ := hist base n g m i+m
def offsets (base n g m i : ℕ) : ℕ := codes base n g m i+cap n g
def cursor (base n g m i : ℕ) : ℕ := offsets base n g m i+m+1
def flat (base n g m i : ℕ) : ℕ := cursor base n g m i+m
def work (base n g m : ℕ) : ℕ := hist base n g m (size n g)

theorem len_le_cap (n g i : ℕ) : len n g i ≤ cap n g := by
  have hn := stop_le n g i
  have hg := length_le n g i
  unfold len cap
  exact le_min (by omega) hg

theorem input_index {n g i j : ℕ} (hg : 0 < g) (hi : i < size n g) (hj : j < len n g i) :
    start g i+j < n := by
  have hlo := start_lt_stop hg hi
  have hhi := stop_le n g i
  unfold len at hj
  omega

theorem start_add_len {n g i : ℕ} (hg : 0 < g) (hi : i < size n g) :
    start g i+len n g i = stop n g i := by
  have hs := start_lt_stop hg hi
  unfold len
  omega

theorem capacity_product_le (n g : ℕ) (hg : 0 < g) : size n g*cap n g ≤ 2*n := by
  by_cases hgn : g ≤ n
  · rw [cap,min_eq_right hgn]
    exact (size_mul_le n g).trans (by omega)
  · by_cases hn : n=0
    · simp [hn,cap]
    · have hdiv : (n-1)/g=0 := Nat.div_eq_of_lt (by omega)
      simp only [cap,min_eq_left (by omega : n ≤ g),size,if_neg hn,hdiv,zero_add,one_mul]
      omega

theorem hist_mono (base n g m : ℕ) : Monotone (hist base n g m) := by
  intro i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

theorem data_le_hist (base n g m i : ℕ) : data base n g ≤ hist base n g m i :=
  Nat.le_add_right _ _

theorem flat_end (base n g m i : ℕ) :
    flat base n g m i+cap n g = hist base n g m (i+1) := by
  unfold flat cursor offsets codes hist stride
  ring

theorem header_end {base n g m i : ℕ} (hi : i < size n g) :
    base+6*i+6 ≤ hist base n g m i := by
  have hb := data_le_hist base n g m i
  unfold data at hb
  omega

theorem flat_end_le_work {base n g m i : ℕ} (hi : i < size n g) :
    flat base n g m i+cap n g ≤ work base n g m := by
  rw [flat_end]
  exact hist_mono base n g m (by omega)

theorem flat_end_le_later {base n g m i k : ℕ} (hik : i < k) :
    flat base n g m i+cap n g ≤ hist base n g m k := by
  rw [flat_end]
  exact hist_mono base n g m (by omega)

theorem work_bound (base n g m : ℕ) (hg : 0 < g) :
    work base n g m ≤ base+4*n+size n g*(3*m+7) := by
  have hc := capacity_product_le n g hg
  unfold work hist data stride
  nlinarith

theorem count_congr {key key' : ℕ → ℕ} {N t : ℕ}
    (he : ∀ i < N, key i=key' i) (ht : t ≤ N) (r : ℕ) :
    count key r t=count key' r t := by
  unfold count
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [he i ((Finset.mem_range.mp hi).trans_le ht)]

theorem offset_congr {key key' : ℕ → ℕ} {N : ℕ}
    (he : ∀ i < N, key i=key' i) (r : ℕ) :
    SourceBuckets.offset key N r=SourceBuckets.offset key' N r := by
  unfold SourceBuckets.offset
  apply Finset.sum_congr rfl
  intro s _
  exact count_congr he le_rfl s

theorem position_congr {key key' : ℕ → ℕ} {N i : ℕ}
    (he : ∀ j < N, key j=key' j) (hi : i < N) :
    position key N i=position key' N i := by
  unfold position
  rw [he i hi,offset_congr he,count_congr he hi.le]

theorem buckets_congr {μ : ℕ → ℤ} {key key' : ℕ → ℕ} {N M offsets flat : ℕ}
    (H : Stored μ key N M offsets flat) (he : ∀ i < N, key i=key' i) :
    Stored μ key' N M offsets flat := by
  refine ⟨?_,?_⟩
  · intro r hr
    rw [← offset_congr he]
    exact H.offsets r hr
  · intro i hi
    rw [← position_congr he hi]
    exact H.indices i hi

def key (f : ℕ → ℤ) (g p m : ℕ) (shift : ℤ) (i j : ℕ) : ℕ :=
  LightSourceResidues.key p m shift (f (start g i+j))

theorem key_lt {f : ℕ → ℤ} {g p m : ℕ} {shift : ℤ} (hm : 0 < m) (i j : ℕ) :
    key f g p m shift i j < m := LightSourceResidues.key_lt hm shift _

end ThreeSum.SourceBandLayout
end

section
/-! unit: Submission.ThreeSum.SourceBandData (from Submission/Submission/ThreeSum/SourceBandData.lean) -/

/-! # Retained original-band headers, histograms, and physical position fibers -/

namespace ThreeSum.SourceBandData

open Light BandPartition SourceBandLayout

structure At (μ : ℕ → ℤ) (f : ℕ → ℤ) (base n g p m : ℕ) (shift : ℤ) (i : ℕ) : Prop where
  headStart : μ (base+6*i) = (start g i : ℤ)
  headLength : μ (base+6*i+1) = (len n g i : ℤ)
  headCodes : μ (base+6*i+2) = (codes base n g m i : ℤ)
  headHist : μ (base+6*i+3) = (hist base n g m i : ℤ)
  headOffsets : μ (base+6*i+4) = (offsets base n g m i : ℤ)
  headFlat : μ (base+6*i+5) = (flat base n g m i : ℤ)
  codesRead : ∀ j < len n g i, μ (codes base n g m i+j) = (key f g p m shift i j : ℤ)
  histRead : ∀ r < m, μ (hist base n g m i+r) = (LightHistogram.count (key f g p m shift i) r (len n g i) : ℤ)
  buckets : SourceBuckets.Stored μ (key f g p m shift i) (len n g i) m
    (offsets base n g m i) (flat base n g m i)

theorem At.transfer {μ ν : ℕ → ℤ} {f : ℕ → ℤ} {base n g p m i : ℕ} {shift : ℤ}
    (H : At μ f base n g p m shift i) (hm : 0 < m)
    (hhead : ∀ q < 6, ν (base+6*i+q)=μ (base+6*i+q))
    (hdata : ∀ x, hist base n g m i ≤ x → x < flat base n g m i+cap n g → ν x=μ x) :
    At ν f base n g p m shift i := by
  have hcap := len_le_cap n g i
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_⟩⟩
  · simpa only [Nat.add_zero] using (hhead 0 (by omega)).trans H.headStart
  · exact (hhead 1 (by omega)).trans H.headLength
  · exact (hhead 2 (by omega)).trans H.headCodes
  · exact (hhead 3 (by omega)).trans H.headHist
  · exact (hhead 4 (by omega)).trans H.headOffsets
  · exact (hhead 5 (by omega)).trans H.headFlat
  · intro j hj
    rw [hdata _ (by unfold codes; omega) (by unfold flat cursor offsets codes; omega)]
    exact H.codesRead j hj
  · intro r hr
    rw [hdata _ (by omega) (by unfold flat cursor offsets codes; omega)]
    exact H.histRead r hr
  · intro r hr
    rw [hdata _ (by unfold offsets codes; omega) (by unfold flat cursor; omega)]
    exact H.buckets.offsets r hr
  · intro j hj
    have hp := SourceBuckets.position_lt (fun q _ => key_lt (f := f) (g := g) (p := p) (shift := shift) hm i q) hj
    rw [hdata _ (by unfold flat cursor offsets codes; omega) (by omega)]
    exact H.buckets.indices j hj

theorem At.of_later {μ ν : ℕ → ℤ} {f : ℕ → ℤ} {base n g p m i k : ℕ} {shift : ℤ}
    (H : At μ f base n g p m shift i)
    (K : KeptBut μ ν (hist base n g m k) (base+6*k) 6)
    (hm : 0 < m) (hik : i < k) (hk : k < size n g) :
    At ν f base n g p m shift i := by
  have he := header_end (m := m) (base := base) hk
  have hb := data_le_hist base n g m i
  have hf := flat_end_le_later (base := base) (n := n) (g := g) (m := m) hik
  unfold data at hb
  apply H.transfer hm
  · intro q hq
    exact K _ ⟨by omega,Or.inl (by omega)⟩
  · intro x hx hxe
    exact K _ ⟨by omega,Or.inr (by omega)⟩

theorem At.of_kept {μ ν : ℕ → ℤ} {f : ℕ → ℤ} {base n g p m i bound : ℕ} {shift : ℤ}
    (H : At μ f base n g p m shift i) (hm : 0 < m) (hi : i < size n g)
    (K : Kept μ ν bound) (hbound : work base n g m ≤ bound) :
    At ν f base n g p m shift i := by
  have he := header_end (base := base) (m := m) hi
  have hf := flat_end_le_work (base := base) (m := m) hi
  have hh : hist base n g m i ≤ flat base n g m i+cap n g := by
    unfold flat cursor offsets codes
    omega
  apply H.transfer hm
  · intro q hq
    exact K _ (by omega)
  · intro x _ hxe
    exact K _ (by omega)

theorem At.histogram_for_host {μ : ℕ → ℤ} {f : ℕ → ℤ} {base n g p m i : ℕ} {shift : ℤ}
    (H : At μ f base n g p m shift i) (r : ℕ) (hr : r < m) :
    μ (hist base n g m i+r) =
      (LightBlockSourceRetainedStages.histogram p m shift (fun j => f (start g i+j)) (len n g i) r : ℤ) :=
  H.histRead r hr

def positions (μ : ℕ → ℤ) (base n g m i r : ℕ) : List ℕ :=
  (SourceBucketView.indices μ (offsets base n g m i) (flat base n g m i) r).map (fun j => start g i+j)

theorem At.mem_positions {μ : ℕ → ℤ} {f : ℕ → ℤ} {base n g p m i r t : ℕ} {shift : ℤ}
    (H : At μ f base n g p m shift i) (hm : 0 < m) (hg : 0 < g)
    (hi : i < size n g) (hr : r < m) :
    t ∈ positions μ base n g m i r ↔
      start g i ≤ t ∧ t < stop n g i ∧ LightSourceResidues.key p m shift (f t)=r := by
  have hs := start_add_len hg hi
  unfold positions
  rw [List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hj,hkey⟩ := (SourceBucketView.mem_indices H.buckets
      (fun q _ => key_lt (f := f) (g := g) (p := p) (shift := shift) hm i q) hr).mp hj
    exact ⟨by omega,by omega,hkey⟩
  · rintro ⟨hlo,hhi,hkey⟩
    have ht : start g i+(t-start g i)=t := by omega
    refine ⟨t-start g i,?_,ht⟩
    apply (SourceBucketView.mem_indices H.buckets
      (fun q _ => key_lt (f := f) (g := g) (p := p) (shift := shift) hm i q) hr).mpr
    exact ⟨by omega,by simpa only [key,ht] using hkey⟩

theorem At.nodup_positions {μ : ℕ → ℤ} {f : ℕ → ℤ} {base n g p m i r : ℕ} {shift : ℤ}
    (H : At μ f base n g p m shift i) (hm : 0 < m) (hr : r < m) :
    (positions μ base n g m i r).Nodup := by
  apply (SourceBucketView.nodup_indices H.buckets
    (fun q _ => key_lt (f := f) (g := g) (p := p) (shift := shift) hm i q) hr).map
  intro x y hxy
  exact Nat.add_left_cancel hxy

end ThreeSum.SourceBandData
end

section
/-! unit: Submission.ThreeSum.SourceBandPairData (from Submission/Submission/ThreeSum/SourceBandPairData.lean) -/

/-! # Two retained original-band catalogs and one shared empty histogram -/

namespace ThreeSum.SourceBandPairData

open Light BandPartition

def leftBase (base : ℕ) : ℕ := base+8
def rightBase (base NL g m : ℕ) : ℕ := SourceBandLayout.work (leftBase base) NL g m
def zeroBase (base NL NR g m : ℕ) : ℕ := SourceBandLayout.work (rightBase base NL g m) NR g m
def next (base NL NR g m : ℕ) : ℕ := zeroBase base NL NR g m+m+1

theorem work_ge (base n g m : ℕ) : base ≤ SourceBandLayout.work base n g m := by
  unfold SourceBandLayout.work SourceBandLayout.hist SourceBandLayout.data
  omega

theorem ordered (base NL NR g m : ℕ) :
    leftBase base ≤ rightBase base NL g m ∧
    rightBase base NL g m ≤ zeroBase base NL NR g m ∧
    zeroBase base NL NR g m < next base NL NR g m := by
  exact ⟨work_ge _ _ _ _,work_ge _ _ _ _,by unfold next; omega⟩

def header (base NL NR g m : ℕ) : List ℤ :=
  [leftBase base,size NL g,rightBase base NL g m,size NR g,
    zeroBase base NL NR g m,next base NL NR g m,NL,NR]

structure Data (μ : ℕ → ℤ) (fL fR : ℕ → ℤ) (base NL NR g p m : ℕ) (shift : ℤ) : Prop where
  left : ∀ i < size NL g, SourceBandData.At μ fL (leftBase base) NL g p m 0 i
  right : ∀ i < size NR g, SourceBandData.At μ fR (rightBase base NL g m) NR g p m shift i
  zero : ∀ r ≤ m, μ (zeroBase base NL NR g m+r)=0

structure Stored (μ : ℕ → ℤ) (fL fR : ℕ → ℤ) (base NL NR g p m : ℕ) (shift : ℤ)
    extends Data μ fL fR base NL NR g p m shift : Prop where
  heads : Seg μ base (header base NL NR g m)

theorem Data.transfer {μ ν : ℕ → ℤ} {fL fR : ℕ → ℤ} {base NL NR g p m : ℕ} {shift : ℤ}
    (H : Data μ fL fR base NL NR g p m shift) (hm : 0 < m)
    (K : ∀ a, leftBase base ≤ a → ν a=μ a) : Data ν fL fR base NL NR g p m shift := by
  have ho := ordered base NL NR g m
  refine ⟨?_,?_,?_⟩
  · intro i hi
    apply (H.left i hi).transfer hm
    · intro q _
      exact K _ (by omega)
    · intro a ha _
      have hb := SourceBandLayout.data_le_hist (leftBase base) NL g m i
      unfold SourceBandLayout.data at hb
      exact K _ (by omega)
  · intro i hi
    apply (H.right i hi).transfer hm
    · intro q _
      exact K _ (by omega)
    · intro a ha _
      have hb := SourceBandLayout.data_le_hist (rightBase base NL g m) NR g m i
      unfold SourceBandLayout.data at hb
      exact K _ (by omega)
  · intro r hr
    exact (K _ (by omega)).trans (H.zero r hr)

theorem Stored.of_kept {μ ν : ℕ → ℤ} {fL fR : ℕ → ℤ}
    {base NL NR g p m bound : ℕ} {shift : ℤ}
    (H : Stored μ fL fR base NL NR g p m shift) (hm : 0 < m)
    (K : Kept μ ν bound) (hb : next base NL NR g m ≤ bound) :
    Stored ν fL fR base NL NR g p m shift := by
  have ho := ordered base NL NR g m
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    exact (H.left i hi).of_kept hm hi K (by change rightBase base NL g m ≤ bound; omega)
  · intro i hi
    exact (H.right i hi).of_kept hm hi K (by change zeroBase base NL NR g m ≤ bound; omega)
  · intro r hr
    exact (K _ (by unfold next at hb; omega)).trans (H.zero r hr)
  · intro i hi
    have hi' : i < 8 := by simpa only [header,List.length_cons,List.length_nil] using hi
    exact (K _ (by unfold leftBase at ho; omega)).trans (H.heads i hi)

theorem Data.empty_buckets {μ : ℕ → ℤ} {fL fR : ℕ → ℤ}
    {base NL NR g p m : ℕ} {shift : ℤ}
    (H : Data μ fL fR base NL NR g p m shift) (key : ℕ → ℕ) :
    SourceBuckets.Stored μ key 0 m (zeroBase base NL NR g m) (next base NL NR g m) := by
  refine ⟨?_,?_⟩
  · intro r hr
    simpa only [SourceBuckets.offset,LightHistogram.count_zero,Finset.sum_const_zero,Nat.cast_zero]
      using H.zero r hr
  · intro i hi
    omega

theorem Data.empty_histogram {μ : ℕ → ℤ} {fL fR v : ℕ → ℤ}
    {base NL NR g p m : ℕ} {shift d : ℤ}
    (H : Data μ fL fR base NL NR g p m shift) (r : ℕ) (hr : r < m) :
    μ (zeroBase base NL NR g m+r)=
      (LightBlockSourceRetainedStages.histogram p m d v 0 r : ℤ) := by
  simpa only [LightBlockSourceRetainedStages.histogram,LightHistogram.count_zero,Nat.cast_zero]
    using H.zero r hr.le

end ThreeSum.SourceBandPairData
end

section
/-! unit: Submission.ThreeSum.SourceBandPartition (from Submission/Submission/ThreeSum/SourceBandPartition.lean) -/

/-! # Exact finite original-position sources for real and padded bands -/

namespace ThreeSum.SourceBandPartition

open BandPartition SourceBandLayout

def source (n g i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun t => start g i ≤ t.val ∧ t.val < stop n g i)

theorem mem_source {n g i : ℕ} {t : Fin n} :
    t ∈ source n g i ↔ start g i ≤ t.val ∧ t.val < stop n g i := by
  simp only [source,Finset.mem_filter,Finset.mem_univ,true_and]

theorem physical_lt {n g i j : ℕ} (hj : j < len n g i) : start g i+j < n := by
  have hs := stop_le n g i
  unfold len at hj
  omega

def equiv (n g i : ℕ) : Fin (len n g i) ≃ source n g i where
  toFun j := ⟨⟨start g i+j.val,physical_lt j.isLt⟩,mem_source.mpr
    ⟨by change start g i ≤ start g i+j.val; omega,
      by change start g i+j.val < stop n g i
         have hj := j.isLt
         unfold len at hj
         omega⟩⟩
  invFun t := ⟨t.val.val-start g i,by
    obtain ⟨hlo,hhi⟩ := mem_source.mp t.property
    unfold len
    omega⟩
  left_inv j := by
    apply Fin.ext
    simp only
    omega
  right_inv t := by
    apply Subtype.ext
    apply Fin.ext
    obtain ⟨hlo,hhi⟩ := mem_source.mp t.property
    simp only
    omega

theorem equiv_value {n g i : ℕ} (f : ℕ → ℤ) (j : Fin (len n g i)) :
    f (start g i+j.val) = f ((equiv n g i j).val.val) := rfl

theorem source_card (n g i : ℕ) : (source n g i).card=len n g i := by
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr (equiv n g i)).symm

theorem len_eq_zero {n g i : ℕ} (hg : 0 < g) (hi : size n g ≤ i) : len n g i=0 := by
  by_cases hn : n=0
  · simp [len,stop,hn]
  · have hdiv : (n-1)/g < i := by
      simpa only [size,if_neg hn,Nat.add_one_le_iff] using hi
    have hmul : n-1 < i*g := (Nat.div_lt_iff_lt_mul hg).mp hdiv
    have hs := stop_le n g i
    unfold len start
    omega

theorem source_eq_empty {n g i : ℕ} (hg : 0 < g) (hi : size n g ≤ i) : source n g i=∅ := by
  apply Finset.card_eq_zero.mp
  rw [source_card,len_eq_zero hg hi]

theorem source_self {n g : ℕ} (hg : 0 < g) (t : Fin n) : t ∈ source n g (t.val/g) :=
  mem_source.mpr (index_bounds hg t.isLt)

theorem source_unique {n g i j : ℕ} {t : Fin n}
    (hi : t ∈ source n g i) (hj : t ∈ source n g j) : i=j := by
  obtain ⟨hil,hih⟩ := mem_source.mp hi
  obtain ⟨hjl,hjh⟩ := mem_source.mp hj
  have his : stop n g i ≤ (i+1)*g := min_le_right _ _
  have hjs : stop n g j ≤ (j+1)*g := min_le_right _ _
  rcases lt_trichotomy i j with h | h | h
  · have hp := Nat.mul_le_mul_right g (show i+1 ≤ j by omega)
    unfold start at *
    omega
  · exact h
  · have hp := Nat.mul_le_mul_right g (show j+1 ≤ i by omega)
    unfold start at *
    omega

end ThreeSum.SourceBandPartition
end

section
/-! unit: Submission.ThreeSum.SourceBandPairSlices (from Submission/Submission/ThreeSum/SourceBandPairSlices.lean) -/

/-! # Padded histogram selection for independently chosen original bands -/

namespace ThreeSum.SourceBandPairSlices

open Light BandPartition SourceBandLayout SourceBandPairData

def histogramPtr (base n g m zero i : ℕ) : ℕ :=
  if i < size n g then hist base n g m i else zero

def histLeft (base NL NR g m i : ℕ) : ℕ :=
  histogramPtr (leftBase base) NL g m (zeroBase base NL NR g m) i

def histRight (base NL NR g m i : ℕ) : ℕ :=
  histogramPtr (rightBase base NL g m) NR g m (zeroBase base NL NR g m) i

def count (NL NR g : ℕ) : ℕ := max (size NL g) (size NR g)

theorem histogram_end {base n g m zero i bound : ℕ}
    (hb : work base n g m ≤ bound) (hz : zero+m ≤ bound) :
    histogramPtr base n g m zero i+m ≤ bound := by
  unfold histogramPtr
  split_ifs with hi
  · have hh := flat_end_le_work (base := base) (m := m) hi
    unfold flat cursor offsets codes at hh
    omega
  · exact hz

theorem left_end (base NL NR g m i : ℕ) :
    histLeft base NL NR g m i+m ≤ next base NL NR g m := by
  have ho := ordered base NL NR g m
  exact histogram_end (by change rightBase base NL g m ≤ next base NL NR g m; omega)
    (by unfold next; omega)

theorem right_end (base NL NR g m i : ℕ) :
    histRight base NL NR g m i+m ≤ next base NL NR g m := by
  exact histogram_end (by change zeroBase base NL NR g m ≤ next base NL NR g m; unfold next; omega)
    (by unfold next; omega)

theorem left_histogram {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {base NL NR g p m i : ℕ} {shift : ℤ}
    (H : Data μ fL fR base NL NR g p m shift) (hg : 0 < g) (r : ℕ) (hr : r < m) :
    μ (histLeft base NL NR g m i+r)=
      (LightBlockSourceRetainedStages.histogram p m 0
        (fun j => fL (start g i+j)) (len NL g i) r : ℤ) := by
  by_cases hi : i < size NL g
  · simpa only [histLeft,histogramPtr,if_pos hi] using (H.left i hi).histogram_for_host r hr
  · rw [histLeft,histogramPtr,if_neg hi,SourceBandPartition.len_eq_zero hg (by omega)]
    exact H.empty_histogram r hr

theorem right_histogram {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {base NL NR g p m i : ℕ} {shift : ℤ}
    (H : Data μ fL fR base NL NR g p m shift) (hg : 0 < g) (r : ℕ) (hr : r < m) :
    μ (histRight base NL NR g m i+r)=
      (LightBlockSourceRetainedStages.histogram p m shift
        (fun j => fR (start g i+j)) (len NR g i) r : ℤ) := by
  by_cases hi : i < size NR g
  · simpa only [histRight,histogramPtr,if_pos hi] using (H.right i hi).histogram_for_host r hr
  · rw [histRight,histogramPtr,if_neg hi,SourceBandPartition.len_eq_zero hg (by omega)]
    exact H.empty_histogram r hr

theorem heads_read {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {base NL NR g p m : ℕ} {shift : ℤ}
    (H : Stored μ fL fR base NL NR g p m shift) :
    μ base=(leftBase base : ℤ) ∧ μ (base+1)=(size NL g : ℤ) ∧
    μ (base+2)=(rightBase base NL g m : ℤ) ∧ μ (base+3)=(size NR g : ℤ) ∧
    μ (base+4)=(zeroBase base NL NR g m : ℤ) ∧ μ (base+5)=(next base NL NR g m : ℤ) ∧
    μ (base+6)=(NL : ℤ) ∧ μ (base+7)=(NR : ℤ) := by
  exact ⟨by simpa [header] using H.heads.getD (i := 0) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 1) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 2) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 3) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 4) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 5) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 6) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 7) (by simp [header]) 0⟩

end ThreeSum.SourceBandPairSlices
end

section
/-! unit: Submission.ThreeSum.SourceBandBankLayout (from Submission/Submission/ThreeSum/SourceBandBankLayout.lean) -/

/-! # Complete source banks per common band with preserved earlier banks -/

namespace ThreeSum.SourceBandBankLayout

open Light LightBlockSourceBatchLayout GlobalEncoding BlockSourceOccurrenceOrder

def span (h J cut : ℕ) : ℕ :=
  LightBlockSourceRetainedHost.space
    (work 0 (LightBlockSourceCatalog.count h J) (J*(512*h)) cut) h J

def baseAt (base h J cut i : ℕ) : ℕ := base+i*span h J cut

theorem work_add (base count W cut : ℕ) : work base count W cut=base+work 0 count W cut := by
  simp only [BlockSourceCatalogCosts.work_address]
  omega

theorem host_space_add (base free h J : ℕ) :
    LightBlockSourceRetainedHost.space (base+free) h J=
      base+LightBlockSourceRetainedHost.space free h J := by
  unfold LightBlockSourceRetainedHost.space LightSourcePreparation.space
    LightBlockSourceHashes.space LightSourceMaskFlags.space LightSourceRetainedStages.space
  omega

theorem complete_end (base h J cut i : ℕ) :
    LightBlockSourceRetainedHost.space
      (work (baseAt base h J cut i) (LightBlockSourceCatalog.count h J) (J*(512*h)) cut) h J=
      baseAt base h J cut (i+1) := by
  rw [work_add,host_space_add]
  unfold baseAt span
  ring

theorem baseAt_mono (base h J cut : ℕ) : Monotone (baseAt base h J cut) := by
  intro i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

theorem work_le_end (base h J cut i : ℕ) :
    work (baseAt base h J cut i) (LightBlockSourceCatalog.count h J) (J*(512*h)) cut ≤
      baseAt base h J cut (i+1) := by
  rw [← complete_end]
  exact (Nat.le_add_right _ _).trans (le_max_left _ _)

theorem word_mono {NL NR NL' NR' h J : ℕ} (hl : NL ≤ NL') (hr : NR ≤ NR') :
    LightBlockSourceRetainedHost.word NL NR h J ≤ LightBlockSourceRetainedHost.word NL' NR' h J := by
  have hpl := Nat.mul_le_mul_left (2^(J*(512*h))) hl
  have hpr := Nat.mul_le_mul_left (2^(J*(512*h))) hr
  unfold LightBlockSourceRetainedHost.word LightSourceRetainedStages.word
  omega

theorem bank_of_kept {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {h J base count cut i bound : ℕ} {μ ν : ℕ → ℤ} {p shift : ℤ}
    {B : Finset β} {b : β → ℤ} {A : Finset γ} {a : γ → ℤ} {q : GlobalOutput h J}
    (H : LightBlockSourceBatch.BankAt μ base count cut i p shift B b A a q)
    (hi : i < count) (K : Kept μ ν bound) (hb : work base count (J*(512*h)) cut ≤ bound) :
    LightBlockSourceBatch.BankAt ν base count cut i p shift B b A a q := by
  have hmask := masks_le_work base count (J*(512*h)) cut
  have hnext := slot_le_masks (base := base) (W := J*(512*h)) (cut := cut)
    (show i+1 ≤ count by omega)
  have hhead := banks_le_work base count (J*(512*h)) cut
  unfold banks at hhead
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj S hS
    have hs := left_cell_lt_next (base := base) (count := count) (i := i) hj hS
    exact (K _ (by omega)).trans (H.left j hj S hS)
  · intro j hj S hS
    have hs := right_cell_lt_next (base := base) (count := count) (i := i) hj hS
    exact (K _ (by omega)).trans (H.right j hj S hS)
  · exact (K _ (by omega)).trans H.headerLeft
  · exact (K _ (by omega)).trans H.headerRight

def At (μ : ℕ → ℤ) (fL fR : ℕ → ℤ) (base NL NR g h J cut : ℕ) (p shift : ℤ) (i : ℕ) : Prop :=
  LightBlockSourceCatalog.Stored μ h J (baseAt base h J cut i) cut p shift
    (SourceBandPartition.source NL g i) (fun t : Fin NL => fL t.val)
    (SourceBandPartition.source NR g i) (fun t : Fin NR => fR t.val)

theorem At.of_kept {μ ν : ℕ → ℤ} {fL fR : ℕ → ℤ} {base NL NR g h J cut i bound : ℕ}
    {p shift : ℤ} (H : At μ fL fR base NL NR g h J cut p shift i)
    (K : Kept μ ν bound) (hb : baseAt base h J cut (i+1) ≤ bound) :
    At ν fL fR base NL NR g h J cut p shift i := by
  intro k hk
  exact bank_of_kept (H k hk) hk K ((work_le_end base h J cut i).trans hb)

theorem At.decoded {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {base NL NR g h J cut i k : ℕ}
    {p shift : ℤ} (H : At μ fL fR base NL NR g h J cut p shift i)
    (hk : k < OutputDecodeRecords.localCount h^J) :
    LightBlockSourceBatch.BankAt μ (baseAt base h J cut i) (LightBlockSourceCatalog.count h J) cut
      (OutputDecodeOccurrenceCode.code (scheduleSize h) (OutputDecodeRecords.layerCount h) J k)
      p shift (SourceBandPartition.source NL g i) (fun t : Fin NL => fL t.val)
      (SourceBandPartition.source NR g i) (fun t : Fin NR => fR t.val)
      ((GlobalKeyEnumeration.globalRecords h J).getD k (OutputDecodeRecords.outputDefault h J)) :=
  LightBlockSourceCatalog.Stored.decoded H hk

end ThreeSum.SourceBandBankLayout
end

section
/-! unit: Submission.ThreeSum.SourceBandBankData (from Submission/Submission/ThreeSum/SourceBandBankData.lean) -/

/-! # Retained common-band source catalog with one occurrence table -/

namespace ThreeSum.SourceBandBankData

open Light GlobalEncoding SourceBandBankLayout OutputDecodeRecords

def first (base : ℕ) : ℕ := base+5
def finish (base NL NR g h J cut : ℕ) : ℕ :=
  baseAt (first base) h J cut (SourceBandPairSlices.count NL NR g)

def header (base NL NR g h J cut occ : ℕ) : List ℤ :=
  [first base,SourceBandPairSlices.count NL NR g,span h J cut,
    finish base NL NR g h J cut,occ]

structure Stored (μ : ℕ → ℤ) (fL fR : ℕ → ℤ) (base NL NR g h J cut occ : ℕ) (p shift : ℤ) : Prop where
  heads : Seg μ base (header base NL NR g h J cut occ)
  banks : ∀ i < SourceBandPairSlices.count NL NR g,
    At μ fL fR (first base) NL NR g h J cut p shift i
  rows : ∀ k < LightBlockSourceCatalog.count h J, ∀ j < J,
    μ (occ+k*J+j)=((OutputDecodeOrder.indices (scheduleSize h) J k).getD j 0 : ℤ)

theorem Stored.decoded {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {base NL NR g h J cut occ i k : ℕ} {p shift : ℤ}
    (H : Stored μ fL fR base NL NR g h J cut occ p shift)
    (hi : i < SourceBandPairSlices.count NL NR g) (hk : k < localCount h^J) :
    LightBlockSourceBatch.BankAt μ (baseAt (first base) h J cut i) (LightBlockSourceCatalog.count h J) cut
      (OutputDecodeOccurrenceCode.code (scheduleSize h) (layerCount h) J k)
      p shift (SourceBandPartition.source NL g i) (fun t : Fin NL => fL t.val)
      (SourceBandPartition.source NR g i) (fun t : Fin NR => fR t.val)
      ((GlobalKeyEnumeration.globalRecords h J).getD k (outputDefault h J)) :=
  (H.banks i hi).decoded hk

theorem Stored.of_kept {μ ν : ℕ → ℤ} {fL fR : ℕ → ℤ}
    {base NL NR g h J cut occ bound : ℕ} {p shift : ℤ}
    (H : Stored μ fL fR base NL NR g h J cut occ p shift)
    (K : Kept μ ν bound) (hocc : occ+LightBlockSourceCatalog.count h J*J ≤ base)
    (hb : finish base NL NR g h J cut ≤ bound) :
    Stored ν fL fR base NL NR g h J cut occ p shift := by
  have hbase : base+5 ≤ finish base NL NR g h J cut := Nat.le_add_right _ _
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hi' : i < 5 := by simpa only [header,List.length_cons,List.length_nil] using hi
    exact (K _ (by omega)).trans (H.heads i hi)
  · intro i hi
    exact (H.banks i hi).of_kept K
      ((baseAt_mono (first base) h J cut (by omega)).trans hb)
  · intro k hk j hj
    have hp := Nat.mul_le_mul_right J (show k+1 ≤ LightBlockSourceCatalog.count h J by omega)
    exact (K _ (by nlinarith)).trans (H.rows k hk j hj)

theorem Stored.heads_read {μ : ℕ → ℤ} {fL fR : ℕ → ℤ}
    {base NL NR g h J cut occ : ℕ} {p shift : ℤ}
    (H : Stored μ fL fR base NL NR g h J cut occ p shift) :
    μ base=(first base : ℤ) ∧ μ (base+1)=(SourceBandPairSlices.count NL NR g : ℤ) ∧
    μ (base+2)=(span h J cut : ℤ) ∧ μ (base+3)=(finish base NL NR g h J cut : ℤ) ∧
    μ (base+4)=(occ : ℤ) :=
  ⟨by simpa [header] using H.heads.getD (i := 0) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 1) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 2) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 3) (by simp [header]) 0,
    by simpa [header] using H.heads.getD (i := 4) (by simp [header]) 0⟩

end ThreeSum.SourceBandBankData
end

section
/-! unit: Submission.ThreeSum.SourceBandFinite (from Submission/Submission/ThreeSum/SourceBandFinite.lean) -/

/-! # The shared source banks in the physical finite reporting domains -/

namespace ThreeSum.SourceBandFinite

open GlobalEncoding OutputDecodeRecords

theorem source_eq_finiteBandPositions (n g i : ℕ) :
    SourceBandPartition.source n g i=BandRawA.finiteBandPositions n g i := by
  ext t
  rw [SourceBandPartition.mem_source,BandRawA.mem_finiteBandPositions,BandRawA.mem_bandPositions]

theorem len_eq_bandLength (n g i : ℕ) : SourceBandLayout.len n g i=BandRawA.bandLength n g i := rfl

theorem occurrence {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {base NL NR g h J cut occ i k : ℕ} {p shift : ℤ}
    (H : SourceBandBankData.Stored μ fL fR base NL NR g h J cut occ p shift)
    (hi : i < SourceBandPairSlices.count NL NR g) (hk : k < LightBlockSourceCatalog.count h J) :
    LightBlockSourceBatch.BankAt μ (SourceBandBankLayout.baseAt (base+5) h J cut i)
      (LightBlockSourceCatalog.count h J) cut k p shift
      (BandRawA.finiteBandPositions NL g i) (fun t : Fin NL => fL t.val)
      (BandRawA.finiteBandPositions NR g i) (fun t : Fin NR => fR t.val)
      (BlockSourceOccurrenceOrder.representative h J k) := by
  simpa only [SourceBandBankData.first,source_eq_finiteBandPositions] using (H.banks i hi) k hk

theorem decoded {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {base NL NR g h J cut occ i k : ℕ} {p shift : ℤ}
    (H : SourceBandBankData.Stored μ fL fR base NL NR g h J cut occ p shift)
    (hi : i < SourceBandPairSlices.count NL NR g) (hk : k < localCount h^J) :
    LightBlockSourceBatch.BankAt μ (SourceBandBankLayout.baseAt (base+5) h J cut i)
      (LightBlockSourceCatalog.count h J) cut
      (OutputDecodeOccurrenceCode.code (scheduleSize h) (layerCount h) J k) p shift
      (BandRawA.finiteBandPositions NL g i) (fun t : Fin NL => fL t.val)
      (BandRawA.finiteBandPositions NR g i) (fun t : Fin NR => fR t.val)
      ((GlobalKeyEnumeration.globalRecords h J).getD k (outputDefault h J)) := by
  simpa only [SourceBandBankData.first,source_eq_finiteBandPositions] using H.decoded hi hk

end ThreeSum.SourceBandFinite
end

section
/-! unit: Submission.ThreeSum.SourceFiniteInputs (from Submission/Submission/ThreeSum/SourceFiniteInputs.lean) -/

/-! # Concrete source inputs from the retained normalization and wanted outputs -/

namespace ThreeSum.SourceFiniteInputs

open Light GlobalEncoding LocalCoverBounds LightLocalCoverLayout LightLocalCoverSchedule

def maps (free h : ℕ) : ℕ := scheduleMaps (LightLocalCoverInit.base free) h
def candidates (free h : ℕ) : ℕ := LightLocalCoverLayout.candidates (LightLocalCoverInit.base free) h
def leftCounts (free h : ℕ) : ℕ := hist0 (LightLocalCoverInit.base free) h
def rightCounts (free h : ℕ) : ℕ := hist1 (LightLocalCoverInit.base free) h

theorem cover_input {μ : ℕ → ℤ} {free h J : ℕ} (H : LightCoverKeyData.Stored μ free h J) :
    BlockSourceCoverInput.Input μ h (maps free h) (candidates free h) (leftCounts free h) (rightCounts free h) :=
  BlockSourceCoverInput.of_cover H.data H.rows H.indices

theorem cover_ends (free h J : ℕ) :
    maps free h+2*(512*h)*scheduleSize h ≤ LightCoverKeyData.keyEnd free h J ∧
    candidates free h+scheduleSize h ≤ LightCoverKeyData.keyEnd free h J ∧
    leftCounts free h+rows h*localPrime h ≤ LightCoverKeyData.keyEnd free h J ∧
    rightCounts free h+rows h*localPrime h ≤ LightCoverKeyData.keyEnd free h J := by
  have hh := LightCoverKeyData.afterCover_le_keyEnd free h J
  obtain ⟨_,hl,hr,_,hc⟩ := LightLocalCoverRetention.table_ends_le (LightLocalCoverInit.base free) h
  have hm : maps free h+2*(512*h)*scheduleSize h=LightCoverKeys.afterCover free h := by
    unfold maps LightCoverKeys.afterCover LightLocalCoverMetadata.nextFree
    rw [Nat.mul_comm (2*(512*h)) (scheduleSize h)]
  exact ⟨hm.le.trans hh,hc.trans hh,hl.trans hh,hr.trans hh⟩

theorem prepared_read {μ : ℕ → ℤ} {values endpoints g : ℕ} {hg : 0 < g}
    {original L : List ℤ} {hs : L.Pairwise (· < ·)}
    (H : LightBandPreprocessing.Represents μ values endpoints g hg original L hs) :
    ∀ j < L.length, μ (values+j)=L.getD j 0 := fun j hj => H.1.getD hj 0

theorem prepared_headers {μ : ℕ → ℤ} {values endpoints g : ℕ} {hg : 0 < g}
    {original L : List ℤ} {hs : L.Pairwise (· < ·)}
    (H : LightBandPreprocessing.Represents μ values endpoints g hg original L hs) :
    μ endpoints=(L.length : ℤ) ∧ μ (endpoints+1)=(BandPartition.size L.length g : ℤ) :=
  ⟨H.2.2.2.1,H.2.2.2.2.1⟩

theorem prepared_bound {μ : ℕ → ℤ} {values endpoints g U : ℕ} {hg : 0 < g}
    {original L : List ℤ} {hs : L.Pairwise (· < ·)}
    (H : LightBandPreprocessing.Represents μ values endpoints g hg original L hs)
    (hb : ∀ z ∈ original, |z| ≤ (U : ℤ)) :
    ∀ j < L.length, |L.getD j 0| ≤ (U : ℤ) := by
  intro j hj
  rw [List.getD_eq_getElem _ _ hj]
  exact hb _ ((H.2.2.1 _).mp (List.getElem_mem hj))

theorem selected_lt (M P h J : ℕ) [NeZero M] (xs : List ℤ) :
    RawAKeyLists.selected M P xs h J < M := by
  rw [← LightGuardedWanted.selected_eq]
  exact LightOriginalOffset.selected_lt ..

theorem selected_abs_le (M P h J : ℕ) [NeZero M] (xs : List ℤ) :
    |(RawAKeyLists.selected M P xs h J : ℤ)| ≤ (M : ℤ) := by
  simpa only [abs_of_nonneg (Int.natCast_nonneg _)] using
    (Int.ofNat_le.mpr (selected_lt M P h J xs).le)

theorem wanted_shift_read {μ : ℕ → ℤ} {free M P h J : ℕ} [NeZero M] {xs : List ℤ}
    (H : LightWantedSetup.Output μ (LightGuardedWanted.wantedFree free h J xs.length) M
      (LightGuardedWanted.left P xs) (LightGuardedWanted.right h J)
      (3*xs.length) (LightGuardedWanted.totalKeys h J) (RawAKeyLists.selected M P xs h J)) :
    μ (LightGuardedWanted.wantedFree free h J xs.length+3)=(RawAKeyLists.selected M P xs h J : ℤ) :=
  H.2.2.2.1

end ThreeSum.SourceFiniteInputs
end

section
/-! unit: Submission.ThreeSum.EncodedColorCoverData (from Submission/Submission/ThreeSum/EncodedColorCoverData.lean) -/

/-! # Read source controls from the actually constructed local-cover header -/

namespace ThreeSum.EncodedColorCoverData

open Light GlobalEncoding LocalCoverBounds SourceFiniteInputs

theorem header_end (free h J : ℕ) : free+20 ≤ LightCoverKeyData.keyEnd free h J :=
  (LightLocalCoverRetention.base_le_nextFree (LightLocalCoverInit.base free) h).trans
    (LightCoverKeyData.afterCover_le_keyEnd free h J)

theorem source_controls {μ : ℕ → ℤ} {free h J : ℕ} (H : LightCoverKeyData.Stored μ free h J) :
    μ (free+6)=(localPrime h : ℤ) ∧ μ (free+7)=(localBucketCap h : ℤ) ∧
    μ (free+8)=(512*h : ℤ) ∧ μ (free+10)=(scheduleSize h : ℤ) ∧
    μ (free+12)=(maps free h : ℤ) ∧ μ (free+13)=(candidates free h : ℤ) ∧
    μ (free+14)=(leftCounts free h : ℤ) ∧ μ (free+15)=(rightCounts free h : ℤ) := by
  have h (i : ℕ) (hi : i < 20) := H.header.getD (i := i)
    (by simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
      LightLocalCoverMetadata.values] using hi) 0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 6 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 7 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 8 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 10 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 12 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 13 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 14 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 15 (by omega)

end ThreeSum.EncodedColorCoverData
end

section
/-! unit: Submission.ThreeSum.EncodedColorPrimeData (from Submission/Submission/ThreeSum/EncodedColorPrimeData.lean) -/

/-! # Retained common-prime metadata for one actual color execution -/

namespace ThreeSum.EncodedColorPrimeData

open Light

def poolBase (free : ℕ) : ℕ := free+6
def prefixBase (free y : ℕ) : ℕ := poolBase free+3*y
def nextFree (free M y : ℕ) : ℕ := prefixBase free y+LightBandPrimeDepth.depth M y+1

def values (free M y p : ℕ) : List ℤ :=
  [p,LightBandPrimeDepth.depth M y,nextFree free M y,poolBase free,LightPrimePool.size y,prefixBase free y]

structure Stored (μ : ℕ → ℤ) (free M y : ℕ) (qs : ℕ → ℕ) : Prop where
  header : Seg μ free (values free M y (qs (LightBandPrimeDepth.depth M y)))
  pool : SegN μ (poolBase free) (LightPrimePool.values y)
  prefixes : ∀ i ≤ LightBandPrimeDepth.depth M y, μ (prefixBase free y+i)=(qs i : ℤ)

theorem Stored.heads_read {μ : ℕ → ℤ} {free M y : ℕ} {qs : ℕ → ℕ} (H : Stored μ free M y qs) :
    μ free=(qs (LightBandPrimeDepth.depth M y) : ℤ) ∧
    μ (free+1)=(LightBandPrimeDepth.depth M y : ℤ) ∧
    μ (free+2)=(nextFree free M y : ℤ) ∧
    μ (free+3)=(poolBase free : ℤ) ∧
    μ (free+4)=(LightPrimePool.size y : ℤ) ∧
    μ (free+5)=(prefixBase free y : ℤ) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [values] using H.header.getD (i := 0) (by simp [values]) 0
  · simpa [values] using H.header.getD (i := 1) (by simp [values]) 0
  · simpa [values] using H.header.getD (i := 2) (by simp [values]) 0
  · simpa [values] using H.header.getD (i := 3) (by simp [values]) 0
  · simpa [values] using H.header.getD (i := 4) (by simp [values]) 0
  · simpa [values] using H.header.getD (i := 5) (by simp [values]) 0

theorem Stored.of_kept {μ ν : ℕ → ℤ} {free M y bound : ℕ} {qs : ℕ → ℕ}
    (H : Stored μ free M y qs) (K : Kept μ ν bound) (hb : nextFree free M y ≤ bound) :
    Stored ν free M y qs := by
  have hs := LightPrimePool.size_le y
  have hb' : free+6+3*y+LightBandPrimeDepth.depth M y+1 ≤ bound := hb
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hi' : i < 6 := by simpa only [values,List.length_cons,List.length_nil] using hi
    exact (K _ (by omega)).trans (H.header i hi)
  · apply H.pool.congr
    intro i hi
    have hi' : i < LightPrimePool.size y := by simpa only [LightPrimePool.size,List.length_map] using hi
    exact K _ (by unfold poolBase; omega)
  · intro i hi
    exact (K _ (by unfold prefixBase poolBase; omega)).trans (H.prefixes i hi)

end ThreeSum.EncodedColorPrimeData
end

section
/-! unit: Submission.ThreeSum.EncodedColorLayout (from Submission/Submission/ThreeSum/EncodedColorLayout.lean) -/

/-! # One compact retained layout for a selected color -/

namespace ThreeSum.EncodedColorLayout

def colors (free : ℕ) : ℕ := free+8
def class0 (free n : ℕ) : ℕ := colors free+n
def class1 (free n : ℕ) : ℕ := class0 free n+n+1
def class2 (free n : ℕ) : ℕ := class1 free n+n+1
def av (free n : ℕ) : ℕ := class2 free n+n+1
def ae (free n : ℕ) : ℕ := av free n+n
def bv (free n : ℕ) : ℕ := ae free n+2+2*n
def be (free n : ℕ) : ℕ := bv free n+n
def cv (free n : ℕ) : ℕ := be free n+2+2*n
def ce (free n : ℕ) : ℕ := cv free n+n
def tables (free n : ℕ) : ℕ := ce free n+2+2*n
def rec (free n g : ℕ) : ℕ := tables free n+ColorBandBounds.count n g
def vals (free n g : ℕ) : ℕ := rec free n g+4*ColorBandBounds.count n g
def normalizedEnd (free n g : ℕ) : ℕ := LightBandRawA.space (vals free n g) (ColorBandBounds.count n g) g
def prime (free n g : ℕ) : ℕ := normalizedEnd free n g+1
def cover (free n g M y : ℕ) : ℕ := EncodedColorPrimeData.nextFree (prime free n g) M y

def normalizedHeads (free n g : ℕ) : List ℤ :=
  [av free n,ae free n,bv free n,be free n,cv free n,ce free n,rec free n g,vals free n g]

theorem normalized_ends_before_count (free n g : ℕ) :
    av free n+n ≤ normalizedEnd free n g ∧ ae free n+2+2*n ≤ normalizedEnd free n g ∧
    bv free n+n ≤ normalizedEnd free n g ∧ be free n+2+2*n ≤ normalizedEnd free n g ∧
    cv free n+n ≤ normalizedEnd free n g ∧ ce free n+2+2*n ≤ normalizedEnd free n g ∧
    tables free n+ColorBandBounds.count n g ≤ normalizedEnd free n g ∧
    rec free n g+4*ColorBandBounds.count n g ≤ normalizedEnd free n g := by
  unfold normalizedEnd LightBandRawA.space LightBandRawA.positionBase LightBandRawA.ownerBase
    LightBandRawA.capacity vals rec tables ce cv be bv ae av
  omega

theorem free_le_normalizedEnd (free n g : ℕ) : free+8 ≤ normalizedEnd free n g := by
  unfold normalizedEnd LightBandRawA.space LightBandRawA.positionBase LightBandRawA.ownerBase
    LightBandRawA.capacity vals rec tables ce cv be bv ae av class2 class1 class0 colors
  omega

theorem normalized_ends (free n g : ℕ) :
    av free n+n ≤ prime free n g ∧ ae free n+2+2*n ≤ prime free n g ∧
    bv free n+n ≤ prime free n g ∧ be free n+2+2*n ≤ prime free n g ∧
    cv free n+n ≤ prime free n g ∧ ce free n+2+2*n ≤ prime free n g ∧
    tables free n+ColorBandBounds.count n g ≤ prime free n g ∧
    rec free n g+4*ColorBandBounds.count n g ≤ prime free n g := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := normalized_ends_before_count free n g
  unfold prime
  omega

theorem free_le_prime (free n g : ℕ) : free+8 ≤ prime free n g := by
  have h := free_le_normalizedEnd free n g
  unfold prime
  omega

theorem prime_le_cover (free n g M y : ℕ) : prime free n g+6 ≤ cover free n g M y := by
  unfold cover EncodedColorPrimeData.nextFree EncodedColorPrimeData.prefixBase EncodedColorPrimeData.poolBase
  omega

theorem normalized_ends_cover (free n g M y : ℕ) :
    av free n+n ≤ cover free n g M y ∧ ae free n+2+2*n ≤ cover free n g M y ∧
    bv free n+n ≤ cover free n g M y ∧ be free n+2+2*n ≤ cover free n g M y ∧
    cv free n+n ≤ cover free n g M y ∧ ce free n+2+2*n ≤ cover free n g M y ∧
    tables free n+ColorBandBounds.count n g ≤ cover free n g M y ∧
    rec free n g+4*ColorBandBounds.count n g ≤ cover free n g M y ∧
    LightBandRawA.space (vals free n g) (ColorBandBounds.count n g) g ≤ cover free n g M y := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := normalized_ends_before_count free n g
  have h := prime_le_cover free n g M y
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ normalizedEnd free n g ≤ _
  unfold prime at h
  omega

end ThreeSum.EncodedColorLayout
end

section
/-! unit: Submission.ThreeSum.LightScales (from Submission/Submission/ThreeSum/LightScales.lean) -/

/-!
# Actual initialization of the integer block schedule

The fixed program computes all initial size parameters from the input
length. It uses the benchmark's proved logarithm, ceiling cube-root and
ceiling-half loops, with exact rounding bridges below. Division is used
only through an actual counting routine on the logarithmic numerator.
-/

namespace ThreeSum.LightScales

open Light ThreeSum.Scales

variable {lim : Limits} {P : Program}

theorem inputBits_le_self (n : ℕ) : inputBits n ≤ n := by
  simpa [inputBits,Nat.log2_eq_log_two] using Nat.log_le_self 2 n

theorem root_le_self (m : ℕ) : Nat.nthRoot 3 m ≤ m :=
  (Nat.le_self_pow (by decide : 3 ≠ 0) (Nat.nthRoot 3 m)).trans
    (Nat.pow_nthRoot_le (Or.inl (by decide : 3 ≠ 0)))

theorem microSize_le_self (m : ℕ) : microSize m ≤ m :=
  (microSize_rounding m).1.trans (root_le_self m)

theorem microHalf_le_self (m : ℕ) : microHalf m ≤ m :=
  (Nat.div_le_self (Nat.nthRoot 3 m) 2).trans (root_le_self m)

theorem blockCount_le (m : ℕ) : blockCount m ≤ 20*m :=
  Nat.mul_le_mul_left 20 (Nat.div_le_self m (100*microSize m))

theorem totalSize_le_self (m : ℕ) : totalSize m ≤ m := by
  have h := totalSize_upper m
  omega

theorem cbrtLeast_successor (m : ℕ) : cbrtLeast (m+1) = Nat.nthRoot 3 m+1 := by
  have hlo : Nat.nthRoot 3 m ^ 3 ≤ m := Nat.pow_nthRoot_le (Or.inl (by decide : 3 ≠ 0))
  have hhi : m < (Nat.nthRoot 3 m+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide) m
  have hup : cbrtLeast (m+1) ≤ Nat.nthRoot 3 m+1 := cbrtLeast_le (by omega)
  have hstrict : Nat.nthRoot 3 m < cbrtLeast (m+1) := by
    by_contra h
    have hp := Nat.pow_le_pow_left (show cbrtLeast (m+1) ≤ Nat.nthRoot 3 m by omega) 3
    have hneed := le_cbrtLeast_pow (m+1)
    omega
  omega

theorem half_cbrtLeast (m : ℕ) : (cbrtLeast (m+1)+1)/2 = microHalf m+1 := by
  rw [cbrtLeast_successor]
  unfold microHalf
  omega

def values (n : ℕ) : List ℤ :=
  [inputBits n,microHalf (inputBits n),muZero n,blockCount (inputBits n),mu n]

/-- Arguments: original input length and destination of the five parameters.
The result is `mu`; the destination stores bits, micro-half, micro-size,
block count, and total size in that order. -/
def body (pLog pCube pHalf pDiv : ℕ) : Stmt :=
  (Stmt.seq (
  .call pLog [v 0] 2 ) (Stmt.seq (
  .call pCube [(Expr.op Op.add (v 2 ) ( k 1))] 3 ) (Stmt.seq (
  .call pHalf [v 3] 4 ) (Stmt.seq (
  .set 5 ((Expr.op Op.sub (v 4 ) ( k 1))) ) (Stmt.seq (
  .set 6 ((Expr.op Op.mul (k 2 ) ( v 5))) ) (Stmt.seq (
  .call pDiv [v 2,(Expr.op Op.mul (k 100 ) ( v 6))] 7 ) (Stmt.seq (
  .set 8 ((Expr.op Op.mul (k 20 ) ( v 7))) ) (Stmt.seq (
  .set 9 ((Expr.op Op.mul (v 8 ) ( v 6))) ) (Stmt.seq (
  .store (v 1) (v 2) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 1 ) ( k 1))) (v 5) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 1 ) ( k 2))) (v 6) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 1 ) ( k 3))) (v 8) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 1 ) ( k 4))) (v 9) ) (
  .set 0 (v 9)
))))))))))))))

def time (n : ℕ) : ℕ := log2Time n + cbrtCeilTime (inputBits n+1) +
  halfTime (cbrtLeast (inputBits n+1)) +
  LightSmallDivide.time (inputBits n) (100*muZero n)+200

theorem meets {pMain pLog pCube pHalf pDiv : ℕ}
    (hmain : P[pMain]? = some (body pLog pCube pHalf pDiv))
    (hlog : P[pLog]? = some log2Body)
    (hcube : P[pCube]? = some cbrtCeilBody)
    (hhalf : P[pHalf]? = some halfBody)
    (hdiv : P[pDiv]? = some LightSmallDivide.body)
    {μ : ℕ → ℤ} {n dst d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : dst+5 ≤ lim.space)
    (hword : ((1000*(n+1) : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P pMain d [n,dst] μ (time n)
      (fun r μ' => r = (mu n : ℤ) ∧ Seg μ' dst (values n) ∧ SameOutside μ μ' dst 5) := by
  have hm : (inputBits n) ≤ n := inputBits_le_self n
  have hm₀ : microSize (inputBits n) ≤ (inputBits n) := microSize_le_self (inputBits n)
  have hh : microHalf (inputBits n) ≤ (inputBits n) := microHalf_le_self (inputBits n)
  have hJ : blockCount (inputBits n) ≤ 20*(inputBits n) := blockCount_le (inputBits n)
  have hmu : totalSize (inputBits n) ≤ (inputBits n) := totalSize_le_self (inputBits n)
  have hu : cbrtLeast ((inputBits n)+1) ≤ (inputBits n)+1 := cbrtLeast_le_self ((inputBits n)+1)
  have hall (x : ℕ) (hx : x ≤ 1000*(n+1)) : (x : ℤ) ≤ lim.word := by
    have hz : (x : ℤ) ≤ ((1000*(n+1) : ℕ) : ℤ) := by exact_mod_cast hx
    exact hz.trans hword
  have hmWord := hall (inputBits n) (by omega)
  have hhWord := hall (microHalf (inputBits n)) (by omega)
  have hm₀Word := hall (microSize (inputBits n)) (by omega)
  have hJWord := hall (blockCount (inputBits n)) (by omega)
  have hmuWord := hall (totalSize (inputBits n)) (by omega)
  have hdenWord : (100 : ℤ)*(microSize (inputBits n) : ℤ) ≤ lim.word := by
    simpa using hall (100*microSize (inputBits n)) (by omega)
  have hproductWord : (blockCount (inputBits n) : ℤ)*(microSize (inputBits n) : ℤ) ≤ lim.word := by
    simpa [totalSize] using hmuWord
  have hproductNonneg : (0 : ℤ) ≤ (blockCount (inputBits n) : ℤ)*(microSize (inputBits n) : ℤ) := by positivity
  have hsizeEq : (2 : ℤ)*(microHalf (inputBits n) : ℤ) = (microSize (inputBits n) : ℤ) := by
    simp [microSize,microHalf]
  have hcountEq : (20 : ℤ)*((inputBits n/(100*microSize (inputBits n)) : ℕ) : ℤ) =
      (blockCount (inputBits n) : ℤ) := by simp [blockCount]
  have hproductEq : (blockCount (inputBits n) : ℤ)*(microSize (inputBits n) : ℤ) =
      (totalSize (inputBits n) : ℤ) := by simp [totalSize]
  apply Meets.of_body hmain
  unfold body time
  have hlogCall := log2_meets (d := d+1) (x := n) hlog μ (hall _ (by omega))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hlogCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hlogCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cbrtCeilTime, halfTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [cbrtCeilTime, halfTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, cbrtCeilTime, halfTime, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro bits μ₁ ⟨hbits,hmem₁⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  have hbits' : bits = ((inputBits n) : ℤ) := by simpa [inputBits,Nat.log2_eq_log_two] using hbits
  have hcubeCall := cbrtCeil_meets (d := d+1) (n := (inputBits n)+1) hcube μ (hall _ (by omega))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcubeCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcubeCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbits', cbrtCeilTime, halfTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbits', cbrtCeilTime, halfTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbits', cbrtCeilTime, halfTime, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro cube μ₂ ⟨hc,hmem₂⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  have hhalfCall := half_meets (d := d+1) (h := cbrtLeast ((inputBits n)+1)) hhalf μ (hall _ (by omega))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hhalfCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hhalfCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc, cbrtCeilTime, halfTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hc, cbrtCeilTime, halfTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hc, cbrtCeilTime, halfTime, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro half μ₃ ⟨hv,hmem₃⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  have hv' : half = ((microHalf (inputBits n)+1 : ℕ) : ℤ) := by simpa [half_cbrtLeast] using hv
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (microHalf (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv', cbrtCeilTime, halfTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hv', cbrtCeilTime, halfTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hv', cbrtCeilTime, halfTime, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (microSize (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsizeEq, cbrtCeilTime, halfTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsizeEq, cbrtCeilTime, halfTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsizeEq, cbrtCeilTime, halfTime, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hdivCall := LightSmallDivide.meets (d := d+1) (a := (inputBits n)) (b := 100*microSize (inputBits n))
    hdiv μ (hall _ (by omega))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hdivCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hdivCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbits', cbrtCeilTime, halfTime, LightSmallDivide.time, muZero, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbits', cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbits', cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> omega)
      on_goal -1 => (rintro q μ₄ ⟨hq,hmem₄⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₄
  have hquotNonneg : (0 : ℤ) ≤ (inputBits n : ℤ)/(100*(microSize (inputBits n) : ℤ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Int.natCast_ediv] using
      (Int.natCast_nonneg (inputBits n/(100*microSize (inputBits n))))
  have hquotWord : (20 : ℤ)*((inputBits n : ℤ)/(100*(microSize (inputBits n) : ℤ))) ≤ lim.word := by
    simpa only [blockCount,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_ediv] using hJWord
  have hqZ : q = (inputBits n : ℤ)/(100*(microSize (inputBits n) : ℤ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Int.natCast_ediv] using hq
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (blockCount (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hqZ, hcountEq, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero, ]; first | omega | (ring_nf; omega)) | omega | (simp [hqZ, hcountEq, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hqZ, hcountEq, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (totalSize (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hproductEq, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero, ]; first | omega | (ring_nf; omega)) | omega | (simp [hproductEq, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hproductEq, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst ((inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbits', cbrtCeilTime, halfTime, LightSmallDivide.time, muZero, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbits', cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbits', cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (microHalf (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero, ]; first | omega | (ring_nf; omega)) | omega | (simp [cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+2) (microSize (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero, ]; first | omega | (ring_nf; omega)) | omega | (simp [cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+3) (blockCount (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero, ]; first | omega | (ring_nf; omega)) | omega | (simp [cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+4) (totalSize (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero, ]; first | omega | (ring_nf; omega)) | omega | (simp [cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (totalSize (inputBits n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero, ]; first | omega | (ring_nf; omega)) | omega | (simp [cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, cbrtCeilTime, halfTime, LightSmallDivide.time, muZero] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp [mu],?_,by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩
  simp [values,seg_cons,muZero,mu]

def program : Program := [body 1 2 3 4,log2Body,cbrtCeilBody,halfBody,LightSmallDivide.body]

theorem program_meets {μ : ℕ → ℤ} {n dst d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : dst+5 ≤ lim.space)
    (hword : ((1000*(n+1) : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim program 0 d [n,dst] μ (time n)
      (fun r μ' => r = (mu n : ℤ) ∧ Seg μ' dst (values n) ∧ SameOutside μ μ' dst 5) :=
  meets rfl rfl rfl rfl rfl hw hspace hword hd

theorem time_bound (n : ℕ) : time n ≤ 500*(inputBits n+1) := by
  have hu := cbrtLeast_le_self (inputBits n+1)
  have hh := Nat.div_le_self (cbrtLeast (inputBits n+1)+1) 2
  have hq := Nat.div_le_self (inputBits n) (100*muZero n)
  unfold time log2Time cbrtCeilTime halfTime LightSmallDivide.time
  simp only [inputBits,Nat.log2_eq_log_two] at *
  omega

/-- A notation-only placement interface for embedding the initializer into a
larger fixed program. -/
structure Procs (P : Program) (pMain : ℕ) where
  pLog : ℕ
  pCube : ℕ
  pHalf : ℕ
  pDiv : ℕ
  main : P[pMain]? = some (body pLog pCube pHalf pDiv)
  log : P[pLog]? = some log2Body
  cube : P[pCube]? = some cbrtCeilBody
  half : P[pHalf]? = some halfBody
  divide : P[pDiv]? = some LightSmallDivide.body

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {n dst d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : dst+5 ≤ lim.space)
    (hword : ((1000*(n+1) : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P pMain d [n,dst] μ (time n)
      (fun r μ' => r = (mu n : ℤ) ∧ Seg μ' dst (values n) ∧ SameOutside μ μ' dst 5) :=
  LightScales.meets S.main S.log S.cube S.half S.divide hw hspace hword hd

end ThreeSum.LightScales
end

section
/-! unit: Submission.ThreeSum.LightGlobalSizes (from Submission/Submission/ThreeSum/LightGlobalSizes.lean) -/

/-!
# Executing global powers and rounded band sizes

This routine consumes the already computed local output count, local prime,
block count, and total inner size. All global powers, the square-root
rounding, and the final ceiling division are actual Light computations.
The square-root loop and quotient loop are included in the stated time.
-/

namespace ThreeSum.LightGlobalSizes

set_option maxHeartbeats 1000000

open Light LocalCoverBounds

def divisor (mu : ℕ) : ℕ := 2^(mu/20)
def root (C J : ℕ) : ℕ := rootCeiling (C^J)
def numerator (C J mu : ℕ) : ℕ := root C J+divisor mu-1
def band (C J mu : ℕ) : ℕ := numerator C J mu/divisor mu

def values (C p J mu : ℕ) : List ℤ :=
  [((C^J : ℕ) : ℤ),((p^J : ℕ) : ℤ),root C J,divisor mu,band C J mu]

def body (pPower pDiv pSqrt : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPower [v 0,v 2] 5 ) (Stmt.seq (
  .call pPower [v 1,v 2] 6 ) (Stmt.seq (
  .call pDiv [v 3,k 20] 7 ) (Stmt.seq (
  .call pPower [k 2,v 7] 8 ) (Stmt.seq (
  .call pSqrt [(Expr.op Op.sub (v 5 ) ( k 1))] 9 ) (Stmt.seq (
  .set 10 ((Expr.op Op.add (v 9 ) ( k 1))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.add (v 10 ) ( (Expr.op Op.sub (v 8 ) ( k 1))))) ) (Stmt.seq (
  .call pDiv [v 11,v 8] 12 ) (Stmt.seq (
  .store (v 4) (v 5) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 4 ) ( k 1))) (v 6) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 4 ) ( k 2))) (v 10) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 4 ) ( k 3))) (v 8) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 4 ) ( k 4))) (v 12) ) (
  .set 0 (v 6)
))))))))))))))

def time (C J mu : ℕ) : ℕ := 2*LightNatPower.time J+
  LightSmallDivide.time mu 20+LightNatPower.time (mu/20)+sqrtTime (C^J-1)+
  LightSmallDivide.time (numerator C J mu) (divisor mu)+300

def word (C p J mu : ℕ) : ℕ := 1000*(C+p+J+mu+C^J+p^J+divisor mu+1)

structure Procs (P : Program) (pMain : ℕ) where
  pPower : ℕ
  pDiv : ℕ
  pSqrt : ℕ
  power : P[pPower]? = some LightNatPower.body
  divide : P[pDiv]? = some LightSmallDivide.body
  sqrt : P[pSqrt]? = some sqrtBody
  main : P[pMain]? = some (body pPower pDiv pSqrt)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {C p J mu dst : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hC : 1 ≤ C) (hp : 1 ≤ p) (hspace : dst+5 ≤ lim.space)
    (hword : (word C p J mu : ℤ) ≤ lim.word) :
    Meets lim P pMain d [C,p,J,mu,dst] μ (time C J mu)
      (fun r μ' => r = ((p^J : ℕ) : ℤ) ∧ Seg μ' dst (values C p J mu) ∧
        SameOutside μ μ' dst 5) := by
  have hMpos : 0 < C^J := Nat.pow_pos (by omega)
  have hRpos : 0 < p^J := Nat.pow_pos (by omega)
  have hDpos : 0 < divisor mu := Nat.two_pow_pos _
  have hroot : root C J ≤ C^J+1 := by
    unfold root rootCeiling
    have hs := Nat.sqrt_le_self (C^J-1)
    omega
  have hrootPos : 0 < root C J := rootCeiling_pos _
  have heLe : mu/20 ≤ mu := Nat.div_le_self _ _
  have hnum : numerator C J mu ≤ C^J+divisor mu+1 := by unfold numerator; omega
  have hband : band C J mu ≤ numerator C J mu := Nat.div_le_self _ _
  have hbound (x : ℕ) (hx : x ≤ word C p J mu) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hconst : (20 : ℤ) ≤ lim.word := hbound 20 (by unfold word; omega)
  have hCw := hbound C (by unfold word; omega)
  have hpw := hbound p (by unfold word; omega)
  have hJw := hbound J (by unfold word; omega)
  have hmuw := hbound mu (by unfold word; omega)
  have hMw := hbound (C^J) (by unfold word; omega)
  have hRw := hbound (p^J) (by unfold word; omega)
  have hMZpos : (0 : ℤ) < (C : ℤ)^J := by exact_mod_cast hMpos
  have hMZw : (C : ℤ)^J ≤ lim.word := by exact_mod_cast hMw
  have hRZpos : (0 : ℤ) < (p : ℤ)^J := by exact_mod_cast hRpos
  have hRZw : (p : ℤ)^J ≤ lim.word := by exact_mod_cast hRw
  have hDw := hbound (divisor mu) (by unfold word; omega)
  have hrw := hbound (root C J) (by unfold word; omega)
  have hnw := hbound (numerator C J mu) (by unfold word; omega)
  have hsumw := hbound (root C J+divisor mu) (by unfold word; omega)
  have hsumZw : (root C J : ℤ)+(divisor mu : ℤ) ≤ lim.word := by exact_mod_cast hsumw
  have hbw := hbound (band C J mu) (by unfold word; omega)
  have hew := hbound (mu/20) (by unfold word; omega)
  have heZ : (0 : ℤ) ≤ (mu : ℤ)/20 := by positivity
  have heZw : (mu : ℤ)/20 ≤ lim.word := by exact_mod_cast hew
  have hpowC (i : ℕ) (hi : i ≤ J) : ((C^i : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right hC hi)).trans hMw
  have hpowP (i : ℕ) (hi : i ≤ J) : ((p^i : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right hp hi)).trans hRw
  have hpowD (i : ℕ) (hi : i ≤ mu/20) : ((2^i : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hi)).trans hDw
  have hsub : ((C^J : ℕ) : ℤ)-1 = ((C^J-1 : ℕ) : ℤ) := by omega
  have hnumEq : (root C J : ℤ)+(divisor mu : ℤ)-1 = (numerator C J mu : ℤ) := by
    unfold numerator
    omega
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightNatPower.meets (d := d+1) S.power μ hJw hpowC) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightNatPower.meets (d := d+1) S.power μ hJw hpowC) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro mval μ₁ ⟨hmval,hmem₁⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  have hmvalZ : mval = (C : ℤ)^J := by simpa only [Nat.cast_pow] using hmval
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightNatPower.meets (d := d+1) S.power μ hJw hpowP) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightNatPower.meets (d := d+1) S.power μ hJw hpowP) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro rval μ₂ ⟨hrval,hmem₂⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  have hrvalZ : rval = (p : ℤ)^J := by simpa only [Nat.cast_pow] using hrval
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSmallDivide.meets (d := d+1) (a := mu) (b := 20) S.divide μ (hbound _ (by unfold word; omega))) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := mu) (b := 20) S.divide μ (hbound _ (by unfold word; omega))) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro e μ₃ ⟨he,hmem₃⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightNatPower.meets (d := d+1) S.power μ hew hpowD) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightNatPower.meets (d := d+1) S.power μ hew hpowD) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he, LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [he, LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, he, LightNatPower.time, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro dval μ₄ ⟨hdval,hmem₄⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₄
  have hdval' : dval = (divisor mu : ℤ) := hdval
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((sqrt_meets (d := d+1) (K := C^J-1) S.sqrt μ (hbound _ (by unfold word; omega))) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (sqrt_meets (d := d+1) (K := C^J-1) S.sqrt μ (hbound _ (by unfold word; omega))) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmvalZ, hsub, LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmvalZ, hsub, LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmvalZ, hsub, LightNatPower.time, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro s μ₅ ⟨hs,hmem₅⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₅
  have hs' : s+1 = (root C J : ℤ) := by
    simpa [root,rootCeiling] using congrArg (fun z : ℤ => z+1) hs
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (root C J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hs', LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hs', LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hs', LightNatPower.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (numerator C J mu : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hdval', hnumEq, LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hdval', hnumEq, LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hdval', hnumEq, LightNatPower.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSmallDivide.meets (d := d+1) (a := numerator C J mu) (b := divisor mu) S.divide μ (hbound _ (by unfold word; omega))) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := numerator C J mu) (b := divisor mu) S.divide μ (hbound _ (by unfold word; omega))) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hdval', LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hdval', LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hdval', LightNatPower.time, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro bval μ₆ ⟨hbval,hmem₆⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₆
  have hbval' : bval = (band C J mu : ℤ) := hbval
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (C^J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmvalZ, LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmvalZ, LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmvalZ, LightNatPower.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (p^J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrvalZ, LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrvalZ, LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrvalZ, LightNatPower.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+2) (root C J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightNatPower.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+3) (divisor mu : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hdval', LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hdval', LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hdval', LightNatPower.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+4) (band C J mu : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbval', LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbval', LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbval', LightNatPower.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (p^J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrvalZ, LightNatPower.time, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrvalZ, LightNatPower.time, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrvalZ, LightNatPower.time, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,by simp [values,seg_cons],by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩

def program : Program := [body 1 2 3,LightNatPower.body,LightSmallDivide.body,sqrtBody]
def procs : Procs program 0 := ⟨1,2,3,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {C p J mu dst : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hC : 1 ≤ C) (hp : 1 ≤ p) (hspace : dst+5 ≤ lim.space)
    (hword : (word C p J mu : ℤ) ≤ lim.word) :
    Meets lim program 0 d [C,p,J,mu,dst] μ (time C J mu)
      (fun r μ' => r = ((p^J : ℕ) : ℤ) ∧ Seg μ' dst (values C p J mu) ∧
        SameOutside μ μ' dst 5) := procs.meets hw hd hC hp hspace hword

theorem band_eq (C J mu : ℕ) : band C J mu = root C J ⌈/⌉ divisor mu := rfl

theorem time_bound (C J mu : ℕ) :
    time C J mu ≤ 1000*(J+mu+root C J+divisor mu+1) := by
  have he := Nat.div_le_self mu 20
  have hb := Nat.div_le_self (numerator C J mu) (divisor mu)
  have hn : numerator C J mu ≤ root C J+divisor mu := Nat.sub_le _ _
  have hs : Nat.sqrt (C^J-1) ≤ root C J := by unfold root rootCeiling; omega
  unfold time LightNatPower.time LightSmallDivide.time sqrtTime
  omega

def localCount (n : ℕ) : ℕ :=
  outputCount (512*Scales.microHalf (Scales.inputBits n)) (Scales.microHalf (Scales.inputBits n))

theorem localCount_pos (n : ℕ) : 0 < localCount n := Nat.choose_pos (by omega)

theorem localCount_pow (n : ℕ) :
    localCount n ^ Scales.blockCount (Scales.inputBits n) = Scales.typedOutputs n := by
  have hwidth : 256*Scales.muZero n = 512*Scales.microHalf (Scales.inputBits n) := by
    rw [Scales.muZero_eq_twice_half]
    ring
  unfold Scales.typedOutputs
  rw [hwidth,Scales.muZero_eq_twice_half]
  rfl

theorem values_scales (n : ℕ) :
    values (localCount n) (Scales.localRadix n) (Scales.blockCount (Scales.inputBits n)) (Scales.mu n) =
      [(Scales.typedOutputs n : ℤ),Scales.radix n,BandScales.bandRoot n,
        BandScales.bandDivisor n,BandScales.bandSize n] := by
  simp only [values,root,localCount_pow,divisor,band,numerator,
    Scales.radix,BandScales.bandRoot,BandScales.bandDivisor,BandScales.bandSize,Nat.ceilDiv_eq_add_pred_div]

end ThreeSum.LightGlobalSizes
end



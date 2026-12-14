-- Prove2me | Definitions.hex_15.hex_7f.Def_WSubmissionThreeSumLightCoverScores
-- name    : WSubmissionThreeSumLightCoverScores
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:07:22.742337+00:00
-- url     : https://prove2.me/theorems/157f2901-883f-5443-a24e-bb78051990d7
-- title:
--   W module Submission.ThreeSum.LightCoverScores
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_e1.hex_fb.Def_WSubmissionThreeSumLightBooleanDot
import Definitions.hex_2d.hex_73.Def_WSubmissionThreeSumLightMinimum
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Computing all local-cover candidate scores

The input is a row-major Boolean cover matrix and an active-target vector.
This literal loop calls the checked Boolean scan once per row and stores
the negative count. A subsequent minimum scan selects the first maximum.
-/

namespace ThreeSum.LightCoverScores

open Light

def score (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ) (cols row : ℕ) : ℕ :=
  LightBooleanDot.dot (matrix row) active cols

def body (pDot : ℕ) : Stmt :=
  .for 5 (v 4) (
    .call pDot [v 0 +' v 5 *' v 3,v 1,v 3] 6 ;;
    .store (v 2 +' v 5) (k 0 -' v 6))

def time (rows cols : ℕ) : ℕ := rows*(LightBooleanDot.time cols+70)+6

def Inv (μ : ℕ → ℤ) (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (src activePtr dst rows cols i : ℕ) (σ : State) : Prop :=
  ∃ (v : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [src,activePtr,dst,cols,rows,i,v],μ'⟩ ∧
    (∀ j < i, μ' (dst+j) = -(score matrix active cols j : ℤ)) ∧
    SameOutside μ μ' dst rows

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pDot : ℕ}
    (hmain : P[pMain]? = some (body pDot))
    (hdot : P[pDot]? = some LightBooleanDot.body)
    {μ : ℕ → ℤ} {src activePtr dst rows cols : ℕ}
    (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsrc : src+rows*cols ≤ dst) (hactive : activePtr+cols ≤ dst)
    (hspace : dst+rows ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hreadActive : ∀ j < cols, μ (activePtr+j) = (active j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hactiveValue : ∀ j < cols, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P pMain d [src,activePtr,dst,cols,rows] μ (time rows cols)
      (fun _ μ' => (∀ i < rows, μ' (dst+i) = -(score matrix active cols i : ℤ)) ∧
        SameOutside μ μ' dst rows) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ matrix active src activePtr dst rows cols)
    rows (LightBooleanDot.time cols+62) ?_ ?_ ?_ ?_
  · refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro j hj
      omega
  · rintro i _ hi _ ⟨v,μ',rfl,written,kept⟩
    have himul : (i+1)*cols ≤ rows*cols := Nat.mul_le_mul_right cols (by omega)
    have hrow : src+i*cols+cols ≤ dst := by nlinarith
    have hrowRead : ∀ j < cols, μ' (src+i*cols+j) = (matrix i j : ℤ) := by
      intro j hj
      rw [kept _ (by omega)]
      exact hread i hi j hj
    have hactRead : ∀ j < cols, μ' (activePtr+j) = (active j : ℤ) := by
      intro j hj
      rw [kept _ (by omega)]
      exact hreadActive j hj
    have hrowSpace : src+i*cols+cols ≤ lim.space := by omega
    have hactiveSpace : activePtr+cols ≤ lim.space := by omega
    have hmul : ((i*cols : ℕ) : ℤ) ≤ lim.word := by
      have hh : i*cols ≤ lim.space := by omega
      exact (by exact_mod_cast hh : ((i*cols : ℕ) : ℤ) ≤ lim.space).trans hw
    have haddr : ((src : ℤ)+(i : ℤ)*cols).toNat = src+i*cols := by
      rw [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
    have hcall := LightBooleanDot.meets (d := d+1) (μ := μ')
      (srcA := src+i*cols) (srcB := activePtr) (n := cols)
      hdot (matrix i) active hw hrowSpace hactiveSpace hrowRead hactRead
      (hmatrix i hi) hactiveValue hword
    have hs : score matrix active cols i ≤ cols :=
      LightBooleanDot.dot_le (matrix i) active (hmatrix i hi) hactiveValue le_rfl
    have hsZ : (score matrix active cols i : ℤ) ≤ lim.word := by
      have hh : score matrix active cols i ≤ lim.space := by omega
      exact (by exact_mod_cast hh : (score matrix active cols i : ℤ) ≤ lim.space).trans hw
    have hsDotZ : (LightBooleanDot.dot (matrix i) active cols : ℤ) ≤ lim.word := hsZ
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddr,LightBooleanDot.time,score] <;> first | omega | (ring_nf; omega)) | omega | (simp [haddr,LightBooleanDot.time,score] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, haddr,LightBooleanDot.time,score] <;> omega)
      on_goal -1 => (rintro r μ₁ ⟨hr,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ₁
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+i) (-(score matrix active cols i : ℤ)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr,score,LightBooleanDot.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr,score,LightBooleanDot.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hr,score,LightBooleanDot.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,r,Function.update μ' (dst+i) (-(score matrix active cols i : ℤ)),
      by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega)]
        exact written j hj
      · simp
    · exact kept.update ⟨by omega,by omega⟩ _
  · rintro _ _ ⟨v,μ',rfl,written,kept⟩
    exact ⟨written,kept⟩
  · rintro i _ _ _ ⟨v,μ',rfl,_,_⟩
    simp

def program : Program := [body 1,LightBooleanDot.body]

theorem program_meets
    {μ : ℕ → ℤ} {src activePtr dst rows cols : ℕ}
    (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsrc : src+rows*cols ≤ dst) (hactive : activePtr+cols ≤ dst)
    (hspace : dst+rows ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hreadActive : ∀ j < cols, μ (activePtr+j) = (active j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hactiveValue : ∀ j < cols, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim program 0 d [src,activePtr,dst,cols,rows] μ (time rows cols)
      (fun _ μ' => (∀ i < rows, μ' (dst+i) = -(score matrix active cols i : ℤ)) ∧
        SameOutside μ μ' dst rows) :=
  meets rfl rfl matrix active hw hd hsrc hactive hspace hread hreadActive hmatrix hactiveValue hword

end ThreeSum.LightCoverScores
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/



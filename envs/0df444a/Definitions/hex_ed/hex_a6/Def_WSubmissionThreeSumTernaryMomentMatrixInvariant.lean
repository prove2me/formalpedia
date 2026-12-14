-- Prove2me | Definitions.hex_ed.hex_a6.Def_WSubmissionThreeSumTernaryMomentMatrixInvariant
-- name    : WSubmissionThreeSumTernaryMomentMatrixInvariant
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:35:30.430839+00:00
-- url     : https://prove2.me/theorems/eda64b0e-8a02-57e0-bd27-dd976692b797
-- title:
--   W module Submission.ThreeSum.TernaryMomentMatrixInvariant
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_47.hex_17.Def_WSubmissionThreeSumTernaryMomentSchedule
import Definitions.hex_2f.hex_d4.Def_WSubmissionThreeSumLightTernaryMomentAccumulate
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! The exact partial-moment invariant of the actual signed channel driver. -/
namespace ThreeSum.TernaryMomentMatrixInvariant
open Light TernaryMomentSchedule

def Holds (reference : ℕ→ℤ) (matrix count terms boundary : ℕ)
    (done : List (ℕ×ℕ)) (score : ℕ→ℕ→ℕ→ℤ) (μ : ℕ→ℤ) : Prop :=
  (∀ k<terms, ∀ i<count, μ (matrix+k*count+i)=aggregate done score k i) ∧
  ∀ a<boundary, (a<matrix ∨ matrix+terms*count≤a) → μ a=reference a

theorem zero {reference μ : ℕ→ℤ} {matrix count terms boundary : ℕ}
    (score : ℕ→ℕ→ℕ→ℤ)
    (hzero : ∀ k<terms, ∀ i<count, μ (matrix+k*count+i)=0)
    (hkeep : SameOutside reference μ matrix (terms*count)) :
    Holds reference matrix count terms boundary [] score μ := by
  refine ⟨?_,?_⟩
  · simpa only [aggregate_nil] using hzero
  · intro a ha haway
    exact hkeep a haway

theorem advance {reference μ ν : ℕ→ℤ} {matrix count terms boundary k j : ℕ}
    (done : List (ℕ×ℕ)) (score : ℕ→ℕ→ℕ→ℤ)
    (hk : k<terms) (hwindow : matrix+terms*count≤boundary)
    (hI : Holds reference matrix count terms boundary done score μ)
    (hrow : ∀ i<count, ν (matrix+k*count+i)=aggregate done score k i+score k j i)
    (hkeep : ∀ a<boundary, (a<matrix+k*count ∨ matrix+k*count+count≤a) → ν a=μ a) :
    Holds reference matrix count terms boundary (done++[(k,j)]) score ν := by
  constructor
  · intro l hl i hi
    have hm := Nat.mul_le_mul_right count (show l+1≤terms by omega)
    simp only [Nat.add_mul,one_mul] at hm
    have hbefore : matrix+l*count+i<boundary := by omega
    by_cases hkl : k=l
    · subst l
      simpa only [aggregate_append,aggregate_cons,aggregate_nil,ite_true,add_zero]
        using hrow i hi
    · have haway : matrix+l*count+i<matrix+k*count ∨
          matrix+k*count+count≤matrix+l*count+i := by
        by_cases hlk : l<k
        · left
          have hh := Nat.mul_le_mul_right count (show l+1≤k by omega)
          simp only [Nat.add_mul,one_mul] at hh
          omega
        · right
          have hh := Nat.mul_le_mul_right count (show k+1≤l by omega)
          simp only [Nat.add_mul,one_mul] at hh
          omega
      rw [hkeep _ hbefore haway,hI.1 l hl i hi]
      simp only [aggregate_append,aggregate_cons,aggregate_nil,hkl,ite_false,add_zero]
  · intro a ha haway
    have hm := Nat.mul_le_mul_right count (show k+1≤terms by omega)
    simp only [Nat.add_mul,one_mul] at hm
    have hr : a<matrix+k*count ∨ matrix+k*count+count≤a := by rcases haway with h|h <;> omega
    exact (hkeep a ha hr).trans (hI.2 a ha haway)

theorem aggregate_abs_le (done : List (ℕ×ℕ)) (score : ℕ→ℕ→ℕ→ℤ)
    (k i V : ℕ) (hscore : ∀ c∈done, |score c.1 c.2 i|≤(V : ℤ)) :
    |aggregate done score k i|≤(done.length : ℤ)*V := by
  induction done with
  | nil => simp
  | cons c cs ih =>
    have ht := ih (fun d hd => hscore d (by simp [hd]))
    have hc := hscore c (by simp)
    rw [aggregate_cons]
    have hs : |(if c.1=k then score c.1 c.2 i else 0 : ℤ)|≤(V : ℤ) := by
      split_ifs <;> first | exact hc | simp
    have hb := (abs_add_le _ _).trans (add_le_add hs ht)
    simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using hb

theorem complete {reference μ : ℕ→ℤ} {matrix count terms boundary : ℕ}
    (score : ℕ→ℕ→ℕ→ℤ)
    (hI : Holds reference matrix count terms boundary (channels terms) score μ) :
    ∀ k<terms, ∀ i<count,
      μ (matrix+k*count+i)=∑ j∈Finset.range (k+1), score k j i := by
  intro k hk i hi
  rw [hI.1 k hk i hi,channel_rows,if_pos hk]

end ThreeSum.TernaryMomentMatrixInvariant
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/



-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.k_sq_mul_Y_ge_Ns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:31:57.669022+00:00
-- url     : https://prove2.me/submissions/4fec6d62-ba8e-4b8b-a2c2-ee5e70082175

import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_c1.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopCountLowerBoundsOfOccurrence
import Theorems.hex_a8.hex_e4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_a_ge
import Theorems.hex_e9.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_basics


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (hC : 32 ≤ X.Ck) : 160 * (X.Ns : ℝ) ≤ Dat.k (r := r) K ^ 2 * X.Y := by
  have B := basics hX
  have ha := a_ge hX
  have hE0 : (0:ℝ) ≤ X.E₀ := Nat.cast_nonneg _
  have hm0 : (0:ℝ) ≤ X.mStar := Nat.cast_nonneg _
  have ha32 : (32:ℝ) ≤ X.a := by linarith
  have hlog : 1 ≤ Real.log X.a := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hNs := B.Ns1
  have hNs2 : (X.Ns : ℝ) ≤ (X.Ns : ℝ) ^ 2 * Real.log X.a := by
    have e1 : (X.Ns : ℝ) ≤ (X.Ns : ℝ) ^ 2 := by nlinarith
    have e2 : (X.Ns : ℝ) ^ 2 ≤ (X.Ns : ℝ) ^ 2 * Real.log X.a :=
      le_mul_of_one_le_right (sq_nonneg _) hlog
    linarith
  have hCk : 32 * ((X.Ns : ℝ) ^ 2 * Real.log X.a) ≤ X.Ck * (X.Ns : ℝ) ^ 2 * Real.log X.a := by
    rw [mul_assoc X.Ck]
    exact mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg _) (by linarith))
  have hP1 := hX.P1
  have hkdef : Dat.k (r := r) K = ((r + K : ℕ) : ℝ) := rfl
  have hk5 : (5:ℝ) ≤ ((r + K : ℕ) : ℝ) := by
    have h := B.k5
    rw [hkdef] at h
    exact h
  have hk32 : 32 * (X.Ns : ℝ) ≤ ((r + K : ℕ) : ℝ) := by linarith
  have hY := hX.Y1
  rw [hkdef]
  have e1 : 0 ≤ ((r + K : ℕ) : ℝ) ^ 2 * (X.Y - 1) := mul_nonneg (sq_nonneg _) (by linarith)
  have e2 : 0 ≤ ((r + K : ℕ) : ℝ) * (((r + K : ℕ) : ℝ) - 5) := mul_nonneg (by linarith) (by linarith)
  nlinarith
end Formalism.MainNotions.SelectionLemmas.Pf

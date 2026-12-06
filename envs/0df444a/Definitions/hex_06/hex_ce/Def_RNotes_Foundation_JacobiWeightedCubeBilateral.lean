-- Prove2me | Definitions.hex_06.hex_ce.Def_RNotes_Foundation_JacobiWeightedCubeBilateral
-- name    : RNotes_Foundation_JacobiWeightedCubeBilateral
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:16:45.850642+00:00
-- url     : https://prove2.me/theorems/06cec6b1-7834-5cf7-894a-4a4b31bbf93c
-- title:
--   Lost Notebook formalization support module Foundation.JacobiWeightedCubeBilateral
-- statement:
--   Support module `RNotes.Foundation.JacobiWeightedCubeBilateral` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.JacobiWeightedCubeBilateral of the rnote repository at 10f18208.

import Definitions.hex_ea.hex_13.Def_RNotes_Foundation_JacobiWeightedCube

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Bilateral form of Jacobi's cubic series

The involution `n ↦ -n-1` preserves the forward triangular exponent and
reverses the sign.  Its unweighted pairs vanish; the linear weights add to
`2m+1`.  Separate Gaussian bounds on both tails justify the reindexing,
including at the zero base.
-/
open Filter Topology
namespace RNotes.JacobiWeightedCube

/-- Integer alternating triangular term, with only natural powers of the
base.  The sign uses the integer unit `negOnePow`. -/
noncomputable def alternatingTerm (t : ℂ) (n : ℤ) : ℂ :=
  (n.negOnePow : ℂ) * t^thetaForwardExponent n

/-- The bilateral linear weight whose paired value is the odd positive
weight in Jacobi's unilateral cubic identity. -/
noncomputable def weightedTerm (t : ℂ) (n : ℤ) : ℂ :=
  (n.negOnePow : ℂ) * (n:ℂ) * t^thetaForwardExponent n

/-- Reflection about minus one half preserves the triangular exponent. -/
theorem forward_reflection (n : ℤ) :
    thetaForwardExponent (-n-1) = thetaForwardExponent n := by
  unfold thetaForwardExponent
  congr 2
  ring

/-- The nonnegative tail in the common triangular normalization. -/
theorem alternating_nat (t : ℂ) (m : ℕ) :
    alternatingTerm t (m:ℤ) = (-1)^m*t^tri m := by
  simp only [alternatingTerm, Int.cast_negOnePow_natCast, thetaForwardExponent_natCast,
    forward_triangular_eq_choose_add, tri]

/-- The negative tail is the negative of the nonnegative tail, pointwise. -/
theorem alternating_neg (t : ℂ) (m : ℕ) :
    alternatingTerm t (-((m:ℤ)+1)) = -((-1)^m*t^tri m) := by
  have he : thetaForwardExponent (-((m:ℤ)+1)) = thetaForwardExponent (m:ℤ) := by
    simpa only [neg_add_rev, sub_eq_add_neg, add_comm] using forward_reflection (m:ℤ)
  simp only [alternatingTerm, Int.negOnePow_neg, Int.negOnePow_succ,
    Int.cast_neg, Units.val_neg, Int.cast_negOnePow_natCast, he,
    thetaForwardExponent_natCast, forward_triangular_eq_choose_add, tri]
  ring

/-- The positive weighted tail. -/
theorem weighted_nat (t : ℂ) (m : ℕ) :
    weightedTerm t (m:ℤ) = (-1)^m*t^tri m*(m:ℂ) := by
  rw [weightedTerm, Int.cast_negOnePow_natCast, thetaForwardExponent_natCast,
    forward_triangular_eq_choose_add]
  simp only [tri, Int.cast_natCast]
  ring

/-- Reflection reverses both the sign and the index weight. -/
theorem weighted_neg (t : ℂ) (m : ℕ) :
    weightedTerm t (-((m:ℤ)+1)) = (-1)^m*t^tri m*((m:ℂ)+1) := by
  have h : weightedTerm t (-((m:ℤ)+1)) =
      alternatingTerm t (-((m:ℤ)+1)) * ((-((m:ℤ)+1):ℤ):ℂ) := by
    simp only [weightedTerm, alternatingTerm]; ring
  rw [h, alternating_neg]
  push_cast
  ring

/-- Each unweighted natural tail is an ordinary Gaussian theta family. -/
theorem summable_alternatingTerm (t : ℂ) (ht : ‖t‖ < 1) :
    Summable (alternatingTerm t) := by
  have hs : Summable (fun m : ℕ => (-1:ℂ)^m*t^tri m) := by
    apply (summable_thetaNatTerm (-t) t ht).congr
    intro m
    rw [thetaNatTerm, neg_pow]
    simp only [tri, pow_add]
    ring
  apply Summable.of_nat_of_neg_add_one
  · simpa only [alternating_nat] using hs
  · simpa only [alternating_neg] using hs.neg

/-- Any scalar weight between zero and `2m+1` fits the same Gaussian
majorant; this controls the two integer tails independently. -/
theorem linear_tail_bound (t : ℂ) (m : ℕ) (w : ℝ)
    (hw0 : 0 ≤ w) (hw : w ≤ 2*(m:ℝ)+1) :
    ‖(-1:ℂ)^m*t^tri m*(w:ℂ)‖ ≤ majorant t m := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0,
    majorant_eq]
  have h6 : (3:ℝ)^m ≤ 6^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  calc
    ‖t‖^tri m*w ≤ ‖t‖^tri m*(3^m) :=
      mul_le_mul_of_nonneg_left (hw.trans (weight_bound m)) (by positivity)
    _ ≤ ‖t‖^tri m*(6^m) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := mul_comm _ _

/-- Independent absolute convergence of both weighted tails, before using
any bilateral identity or residue decomposition. -/
theorem summable_weightedTerm (t : ℂ) (ht : ‖t‖ < 1) : Summable (weightedTerm t) := by
  apply Summable.of_nat_of_neg_add_one
  · apply (summable_majorant t ht).of_norm_bounded
    intro m
    rw [weighted_nat]
    exact_mod_cast linear_tail_bound t m (m:ℝ) (by positivity) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  · apply (summable_majorant t ht).of_norm_bounded
    intro m
    rw [weighted_neg]
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
      linear_tail_bound t m ((m:ℝ)+1) (by positivity) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])

/-- The unweighted companion vanishes by exact reflected pairs. -/
theorem alternating_tsum_eq_zero (t : ℂ) (ht : ‖t‖ < 1) :
    (∑' n : ℤ, alternatingTerm t n) = 0 := by
  rw [← tsum_nat_add_neg_add_one (summable_alternatingTerm t ht)]
  simp only [alternating_nat, alternating_neg, add_neg_cancel, tsum_zero]

/-- Jacobi's cubic identity in the integer convention required by the
five-class dissection, with all powers defined at the zero base. -/
theorem eulerFunction_cube_bilateral (t : ℂ) (ht : ‖t‖ < 1) :
    eulerFunction t ^ 3 = ∑' n : ℤ, weightedTerm t n := by
  rw [← tsum_nat_add_neg_add_one (summable_weightedTerm t ht),
    eulerFunction_cube_unilateral t ht]
  apply tsum_congr
  intro m
  rw [weighted_nat, weighted_neg, forward_triangular_eq_choose_add]
  simp only [tri]
  push_cast
  ring

end RNotes.JacobiWeightedCube



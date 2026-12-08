-- Prove2me | Definitions.hex_71.hex_b3.Def_RNotes_Foundation_JacobiWeightedCubeDissection
-- name    : RNotes_Foundation_JacobiWeightedCubeDissection
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T22:29:00.432071+00:00
-- url     : https://prove2.me/theorems/71b38bf3-d0a6-5fca-86e8-bf3ec4adc669
-- title:
--   Lost Notebook formalization support module Foundation.JacobiWeightedCubeDissection
-- statement:
--   Support module `RNotes.Foundation.JacobiWeightedCubeDissection` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.JacobiWeightedCubeDissection of the rnote repository at 0e5db5df.

import Definitions.hex_06.hex_ce.Def_RNotes_Foundation_JacobiWeightedCubeBilateral
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Definitions.hex_70.hex_0e.Def_RNotes_PartI_Chapter01_Probe_split

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Weighted five-dissection of Jacobi's cube

The five residue classes of the integer index are paired by reflection.
All exponent identities are established in the integers before casting to
natural exponents; thus the finite algebra and the final identity include
the zero base.  Gaussian bounds establish absolute convergence independently
of the dissection.  This is the series-side producer for Part I, Entry 1.3.1.
-/
open Filter Topology
namespace RNotes.JacobiWeightedCube

/-- The two source weighted quadratic exponents.  The parameter is kept
integer-valued to match `n(5n+c)/2`; theorems use `c=1` or `c=3`. -/
def weightedExponent (c n : ℤ) : ℕ := (n*(5*n+c)/2).toNat

/-- Source weighted theta summand, retaining its signed linear coefficient. -/
noncomputable def weightedThetaTerm (c : ℤ) (q : ℂ) (n : ℤ) : ℂ :=
  (n.negOnePow : ℂ)*((10*n+c:ℤ):ℂ)*q^weightedExponent c n

/-- The source series `H_c`, interpreted analytically only with the
summability proved below. -/
noncomputable def weightedTheta (c : ℤ) (q : ℂ) : ℂ := ∑' n, weightedThetaTerm c q n

/-- A positive decomposition of the first weighted exponent. -/
theorem weightedExponent_one (n : ℤ) :
    weightedExponent 1 n = 3*thetaForwardExponent n + 2*thetaBackwardExponent n := by
  have he : n*(5*n+1) = 2*(3*thetaForwardInteger n + 2*thetaBackwardInteger n) := by
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  unfold weightedExponent
  rw [he, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (by nlinarith [thetaForwardInteger_nonneg n, thetaBackwardInteger_nonneg n])]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]

/-- A positive decomposition of the second weighted exponent. -/
theorem weightedExponent_three (n : ℤ) :
    weightedExponent 3 n = 4*thetaForwardExponent n + thetaBackwardExponent n := by
  have he : n*(5*n+3) = 2*(4*thetaForwardInteger n + thetaBackwardInteger n) := by
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  unfold weightedExponent
  rw [he, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (by nlinarith [thetaForwardInteger_nonneg n, thetaBackwardInteger_nonneg n])]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]

/-- The exact integer value of each natural weighted exponent. -/
theorem two_mul_weightedExponent (c n : ℤ) (hc : c=1 ∨ c=3) :
    2*(weightedExponent c n : ℤ) = n*(5*n+c) := by
  rcases hc with rfl | rfl
  · rw [weightedExponent_one]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  · rw [weightedExponent_three]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]

/-- A source exponent dominates the square of the integer index. -/
theorem weightedExponent_lower (c n : ℤ) (hc : c=1 ∨ c=3) :
    n.natAbs^2 ≤ weightedExponent c n := by
  have hsq : (thetaForwardExponent n : ℤ) + thetaBackwardExponent n = n^2 := by
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  zify
  rw [sq_abs]
  rcases hc with rfl | rfl
  · rw [weightedExponent_one]
    push_cast
    nlinarith [Nat.cast_nonneg (thetaForwardExponent n) (α := ℤ),
      Nat.cast_nonneg (thetaBackwardExponent n) (α := ℤ)]
  · rw [weightedExponent_three]
    push_cast
    nlinarith [Nat.cast_nonneg (thetaForwardExponent n) (α := ℤ),
      Nat.cast_nonneg (thetaBackwardExponent n) (α := ℤ)]

/-- A common exponential envelope for both signed linear weights. -/
theorem weighted_linear_bound (m : ℕ) : (10*(m:ℝ)+3) ≤ 3*5^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    simp only [Nat.cast_succ, pow_succ]
    nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- The square Gaussian is an existing unilateral theta family. -/
theorem square_gaussian_eq (q : ℂ) (m : ℕ) :
    3*‖thetaNatTerm (5*q) (q^2) m‖ = 3*5^m*‖q‖^(m^2) := by
  have he : 2*Nat.choose m 2+m = m^2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [choose_two_succ]; nlinarith
  simp only [thetaNatTerm, norm_mul, norm_pow, mul_pow]
  norm_num only [Complex.norm_ofNat]
  rw [← pow_mul, mul_assoc, ← pow_add, show m + 2*Nat.choose m 2 = m^2 by omega]
  ring

/-- Gaussian convergence on the square base holds throughout the disk. -/
theorem summable_square_gaussian (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ => 3*5^m*‖q‖^(m^2)) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  simpa only [square_gaussian_eq] using
    (summable_thetaNatTerm (5*q) (q^2) hq2).norm.mul_left (3:ℝ)

/-- A norm bound independent of the sign of the integer index.  In
particular, the origin needs no reciprocal powers or cancellation. -/
theorem weightedThetaTerm_bound (c : ℤ) (hc : c=1 ∨ c=3) (q : ℂ)
    (hq : ‖q‖ < 1) (n : ℤ) :
    ‖weightedThetaTerm c q n‖ ≤ 3*5^n.natAbs*‖q‖^(n.natAbs^2) := by
  have hs : ‖(n.negOnePow : ℂ)‖ = 1 := by
    rw [Int.cast_negOnePow, norm_zpow]
    norm_num
  have hcabs : ‖(c:ℂ)‖ ≤ 3 := by rcases hc with rfl | rfl <;> norm_num
  have hnabs : ‖(n:ℂ)‖ = (n.natAbs:ℝ) := by simp
  have hw : ‖((10*n+c:ℤ):ℂ)‖ ≤ 10*(n.natAbs:ℝ)+3 := by
    push_cast
    calc
      ‖10*(n:ℂ)+(c:ℂ)‖ ≤ ‖10*(n:ℂ)‖+‖(c:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by simpa [norm_mul, hnabs] using add_le_add_left hcabs (10*(n.natAbs:ℝ))
  have hp : ‖q‖^weightedExponent c n ≤ ‖q‖^(n.natAbs^2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (weightedExponent_lower c n hc)
  simp only [weightedThetaTerm, norm_mul, norm_pow, hs, one_mul]
  exact mul_le_mul (hw.trans (weighted_linear_bound n.natAbs)) hp
    (by positivity) (by positivity)

/-- Independent absolute convergence of the two weighted theta series. -/
theorem summable_weightedThetaTerm (c : ℤ) (hc : c=1 ∨ c=3)
    (q : ℂ) (hq : ‖q‖ < 1) : Summable (weightedThetaTerm c q) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply (summable_square_gaussian q hq).of_norm_bounded
    intro m
    simpa using weightedThetaTerm_bound c hc q hq (m:ℤ)
  · apply (summable_square_gaussian q hq).of_norm_bounded
    intro m
    simpa using weightedThetaTerm_bound c hc q hq (-(m:ℤ))

/-! ## Exact finite residue algebra -/

/-- The three distinct triangular powers in the five residue classes. -/
theorem residue_exponents (n : ℤ) :
    thetaForwardExponent (5*n) = 5*weightedExponent 1 n ∧
    thetaForwardExponent (5*n+1) = 1+5*weightedExponent 3 n ∧
    thetaForwardExponent (5*n+2) = 3+25*thetaForwardExponent n := by
  have h0 := two_mul_thetaForwardInteger (5*n)
  have h1 := two_mul_thetaForwardInteger (5*n+1)
  have h2 := two_mul_thetaForwardInteger (5*n+2)
  have hn := two_mul_thetaForwardInteger n
  have hw1 := two_mul_weightedExponent 1 n (Or.inl rfl)
  have hw3 := two_mul_weightedExponent 3 n (Or.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, thetaForwardExponent_cast]
    nlinarith

/-- Multiplication by five preserves the alternating integer sign. -/
theorem sign_five (n : ℤ) : ((5*n).negOnePow : ℂ) = (n.negOnePow : ℂ) := by
  rw [show 5*n = n+2*(2*n) by ring, Int.negOnePow_add, Int.negOnePow_two_mul]
  simp

/-- Reflection reverses the alternating sign and the linear coefficient. -/
theorem weighted_reflection (t : ℂ) (n : ℤ) :
    weightedTerm t (-n-1) = (n.negOnePow:ℂ)*((n:ℂ)+1)*t^thetaForwardExponent n := by
  rw [weightedTerm, forward_reflection]
  rw [show -n-1 = -(n+1) by ring, Int.negOnePow_neg, Int.negOnePow_succ]
  push_cast
  ring

/-- The paired five-class algebra is pointwise and independent of
convergence.  It therefore remains valid at every complex base. -/
theorem five_pair_certificate (r : ℂ) (n : ℤ) :
    weightedTerm r (5*n) + weightedTerm r (-5*n-1) +
      weightedTerm r (5*n+1) + weightedTerm r (-5*n-2) + weightedTerm r (5*n+2) =
    weightedThetaTerm 1 (r^5) n - r*weightedThetaTerm 3 (r^5) n +
      r^3*(5*weightedTerm (r^25) n + 2*alternatingTerm (r^25) n) := by
  have h1 : ((5*n+1).negOnePow:ℂ) = -(n.negOnePow:ℂ) := by
    rw [Int.negOnePow_succ]
    simpa using congrArg Neg.neg (sign_five n)
  have h2 : ((5*n+2).negOnePow:ℂ) = (n.negOnePow:ℂ) := by
    rw [show 5*n+2 = 5*n+2*1 by ring, Int.negOnePow_add, Int.negOnePow_two_mul]
    simpa using sign_five n
  rw [show -5*n-1 = -(5*n)-1 by ring, weighted_reflection,
    show -5*n-2 = -(5*n+1)-1 by ring, weighted_reflection]
  simp only [weightedTerm, alternatingTerm, weightedThetaTerm,
    (residue_exponents n).1, (residue_exponents n).2.1, (residue_exponents n).2.2,
    sign_five, h1, h2, pow_add, pow_mul, pow_one]
  push_cast
  ring

/-- The affine reflection used to orient residue classes three and four. -/
def reflectionEquiv : ℤ ≃ ℤ where
  toFun n := -n-1
  invFun n := -n-1
  left_inv n := by dsimp; ring
  right_inv n := by dsimp; ring

/-- General absolutely convergent five-class reindexing.  The underlying
modulus-five bijection is already proved in the repository. -/
theorem tsum_five_pairs (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n, f n) = ∑' n, (f (5*n)+f (-5*n-1)+f (5*n+1)+f (-5*n-2)+f (5*n+2)) := by
  have hs (a b : ℤ) (ha : a ≠ 0) : Summable (fun n => f (a*n+b)) :=
    hf.comp_injective (by intro x y h; exact mul_left_cancel₀ ha (by linarith))
  have h0 : Summable (fun n => f (5*n)) := by simpa using hs 5 0 (by norm_num)
  have hm1 : Summable (fun n => f (-5*n-1)) := by simpa only [sub_eq_add_neg] using hs (-5) (-1) (by norm_num)
  have h1 := hs 5 1 (by norm_num)
  have hm2 : Summable (fun n => f (-5*n-2)) := by simpa only [sub_eq_add_neg] using hs (-5) (-2) (by norm_num)
  have h2 := hs 5 2 (by norm_num)
  have hr3 : (∑' n, f (5*n+3)) = ∑' n, f (-5*n-2) := by
    rw [← reflectionEquiv.tsum_eq (fun n => f (5*n+3))]
    apply tsum_congr
    intro n
    congr 1
    change 5*(-n-1)+3 = -5*n-2
    ring
  have hr4 : (∑' n, f (5*n+4)) = ∑' n, f (-5*n-1) := by
    rw [← reflectionEquiv.tsum_eq (fun n => f (5*n+4))]
    apply tsum_congr
    intro n
    congr 1
    change 5*(-n-1)+4 = -5*n-1
    ring
  rw [(((h0.add hm1).add h1).add hm2).tsum_add h2,
    ((h0.add hm1).add h1).tsum_add hm2, (h0.add hm1).tsum_add h1, h0.tsum_add hm1,
    tsum_split_mod5 f hf, hr3, hr4]
  simp only [add_zero]
  ring

/-- The zero-safe five-dissection of Jacobi's cube.  This identity uses
only the weighted series and Euler product; reciprocal normalization is a
separate product-side argument. -/
theorem eulerFunction_cube_five_dissection (r : ℂ) (hr : ‖r‖ < 1) :
    eulerFunction r^3 = weightedTheta 1 (r^5) - r*weightedTheta 3 (r^5) +
      5*r^3*eulerFunction (r^25)^3 := by
  have hr5 : ‖r^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hr25 : ‖r^25‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hs1 := summable_weightedThetaTerm 1 (Or.inl rfl) (r^5) hr5
  have hs3 := (summable_weightedThetaTerm 3 (Or.inr rfl) (r^5) hr5).mul_left r
  have hsw := (summable_weightedTerm (r^25) hr25).mul_left (5:ℂ)
  have hsa := (summable_alternatingTerm (r^25) hr25).mul_left (2:ℂ)
  rw [eulerFunction_cube_bilateral r hr, tsum_five_pairs _ (summable_weightedTerm r hr)]
  simp_rw [five_pair_certificate]
  rw [(hs1.sub hs3).tsum_add ((hsw.add hsa).mul_left (r^3)), hs1.tsum_sub hs3,
    tsum_mul_left, tsum_mul_left, hsw.tsum_add hsa, tsum_mul_left, tsum_mul_left,
    alternating_tsum_eq_zero _ hr25, ← eulerFunction_cube_bilateral _ hr25]
  simp only [weightedTheta, mul_zero, add_zero]
  ring

/-- The source weighted series has the expected constant term at the
origin; every nonzero integer index has a positive quadratic exponent. -/
theorem weightedTheta_zero (c : ℤ) (hc : c=1 ∨ c=3) : weightedTheta c 0 = (c:ℂ) := by
  unfold weightedTheta
  rw [tsum_eq_single 0]
  · simp [weightedThetaTerm, weightedExponent]
  · intro n hn
    have hp : weightedExponent c n ≠ 0 := by
      have hl := weightedExponent_lower c n hc
      have hn' : n.natAbs ≠ 0 := by simpa using hn
      have hh : 0 < n.natAbs^2 := pow_pos (Nat.pos_of_ne_zero hn') _
      omega
    simp [weightedThetaTerm, zero_pow hp]

end RNotes.JacobiWeightedCube



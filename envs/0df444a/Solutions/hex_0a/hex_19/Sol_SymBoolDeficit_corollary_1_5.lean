-- Prove2me | solution 1 for SymBoolDeficit.corollary_1_5
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:12:05.810159+00:00
-- url     : https://prove2.me/submissions/d8d1f071-4e73-459c-bf48-48b275cb3bf0

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
import Definitions.hex_05.hex_1d.Def_SymBoolFunc_BooleanFourier
import Definitions.hex_64.hex_30.Def_SymBoolFunc_ResilientFunctions
import Definitions.hex_5b.hex_02.Def_SymBoolDeficit_Profile
import Definitions.hex_aa.hex_cc.Def_SymBoolDeficit_Cube
import Theorems.hex_a8.hex_37.Thm_SymBoolFunc_one_third_log_bound

section

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

end

section

namespace SymBoolFunc

open Polynomial

theorem boolValue_injective {K : Type*} [Zero K] [One K] [NeZero (1 : K)] :
    Function.Injective (boolValue (K := K)) := by
  intro a b hab
  cases a <;> cases b <;> simp_all

section Interpolation

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem degree_gridInterpolant_lt (H : Fin (n + 1) → K) :
    (gridInterpolant H).degree < (n + 1 : ℕ) := by
  simpa [gridInterpolant] using Lagrange.degree_interpolate_lt (s := Finset.univ) H
    (grid_injective (K := K) (n := n)).injOn

theorem natDegree_gridInterpolant_le (H : Fin (n + 1) → K) :
    (gridInterpolant H).natDegree ≤ n := by
  apply Polynomial.natDegree_le_of_degree_le
  simpa [gridInterpolant] using Lagrange.degree_interpolate_le (s := Finset.univ) H
    (grid_injective (K := K) (n := n)).injOn

theorem gridInterpolant_eq_zero_iff (H : Fin (n + 1) → K) :
    gridInterpolant H = 0 ↔ ∀ i, H i = 0 := by
  constructor
  · intro h i
    simpa [h] using (eval_gridInterpolant H i).symm
  · intro h
    have : H = fun _ => 0 := funext h
    simp [this]

end Interpolation

theorem degree_le {n : ℕ} (F : Profile n) : degree F ≤ n :=
  natDegree_gridInterpolant_le _

theorem deficit_add_degree {n : ℕ} (F : Profile n) : deficit F + degree F = n :=
  Nat.sub_add_cancel (degree_le F)

theorem deficit_le_maxDeficit {n : ℕ} {F : Profile n} (hF : Nonconstant F) :
    deficit F ≤ maxDeficit n := by
  classical
  exact Finset.le_sup (f := deficit) (by simp [hF])

theorem nonconstant_interpolant_ne_const {n : ℕ} {F : Profile n} (hF : Nonconstant F)
    (c : ℚ) : interpolant F ≠ C c := by
  intro h
  obtain ⟨i, j, hij⟩ := hF
  apply hij
  apply boolValue_injective (K := ℚ)
  have hi := eval_interpolant F i
  have hj := eval_interpolant F j
  simp only [h, eval_C] at hi hj
  exact hi.symm.trans hj

theorem nonconstant_interpolant_ne_zero {n : ℕ} {F : Profile n} (hF : Nonconstant F) :
    interpolant F ≠ 0 := by
  simpa using nonconstant_interpolant_ne_const hF 0

/-- The root-count part of Lemma `lem:degree-and-moments`. -/
theorem root_count_degree_lower_bound {n : ℕ} {F : Profile n} (hF : Nonconstant F) :
    n + 1 ≤ 2 * degree F := by
  by_contra hn
  have hdeg : (interpolant F * (interpolant F - 1)).natDegree < n + 1 := by
    have hsub : (interpolant F - 1).natDegree ≤ (interpolant F).natDegree := by
      simpa using (Polynomial.natDegree_sub_le (interpolant F) 1)
    have hmul := Polynomial.natDegree_mul_le (p := interpolant F) (q := interpolant F - 1)
    dsimp [degree] at hn
    omega
  have hz : interpolant F * (interpolant F - 1) = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
      (Finset.univ : Finset (Fin (n + 1))) (grid_injective (K := ℚ)).injOn
    · simp only [Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg)
    · intro i _
      simp only [eval_mul, eval_sub, eval_one, eval_interpolant]
      cases F i <;> norm_num
  rcases mul_eq_zero.mp hz with h | h
  · exact nonconstant_interpolant_ne_zero hF h
  · exact nonconstant_interpolant_ne_const hF 1 (by simpa using sub_eq_zero.mp h)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

/-- Alternating binomial pairing with a polynomial. -/
def alternatingSum (n : ℕ) (p : K[X]) : K :=
  ∑ k ∈ range (n + 1), (-1 : K) ^ k * (n.choose k : K) * p.eval (k : K)

omit [CharZero K] in
private theorem sign_reverse {n k : ℕ} (hk : k ≤ n) :
    (-1 : K) ^ n * (-1 : K) ^ (n - k) = (-1 : K) ^ k := by
  calc
    (-1 : K) ^ n * (-1 : K) ^ (n - k) =
        ((-1 : K) ^ (n - k) * (-1 : K) ^ k) * (-1 : K) ^ (n - k) := by
      congr 1
      rw [← pow_add, Nat.sub_add_cancel hk]
    _ = ((-1 : K) * (-1 : K)) ^ (n - k) * (-1 : K) ^ k := by
      rw [mul_pow]
      ring
    _ = (-1 : K) ^ k := by simp

omit [CharZero K] in
theorem alternatingSum_eq_forwardDiff (n : ℕ) (p : K[X]) :
    alternatingSum n p = (-1 : K) ^ n * (fwdDiff (1 : K))^[n] p.eval 0 := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
  unfold alternatingSum
  apply Finset.sum_congr rfl
  intro k hk
  simp only [zero_add, nsmul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [← mul_assoc, ← mul_assoc, sign_reverse (Nat.le_of_lt_succ (mem_range.mp hk))]

omit [CharZero K] in
theorem alternatingSum_eq_zero_of_degree_lt {n : ℕ} {p : K[X]}
    (hp : p.degree < n) : alternatingSum n p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [alternatingSum]
  · rw [alternatingSum_eq_forwardDiff,
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
        ((Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp)]
    simp

omit [CharZero K] in
theorem alternatingSum_top (p : K[X]) :
    alternatingSum p.natDegree p =
      (-1 : K) ^ p.natDegree * p.leadingCoeff * (p.natDegree.factorial : K) := by
  rw [alternatingSum_eq_forwardDiff, Polynomial.fwdDiff_iter_degree_eq_factorial]
  simp [mul_assoc]

theorem alternatingSum_ne_zero_of_natDegree_eq {n : ℕ} {p : K[X]}
    (hp : p ≠ 0) (hd : p.natDegree = n) : alternatingSum n p ≠ 0 := by
  rw [← hd, alternatingSum_top]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (leadingCoeff_ne_zero.mpr hp)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem moment_eq_alternatingSum {n : ℕ} (H : Fin (n + 1) → K) (j : ℕ) :
    moment H j = alternatingSum n (X ^ j * gridInterpolant H) := by
  unfold moment alternatingSum
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [eval_mul, eval_pow, mul_assoc]

theorem moment_eq_zero_of_degree_add_lt {n j : ℕ} (H : Fin (n + 1) → K)
    (h : (gridInterpolant H).natDegree + j < n) : moment H j = 0 := by
  rw [moment_eq_alternatingSum]
  apply alternatingSum_eq_zero_of_degree_lt
  have hd : (X ^ j * gridInterpolant H).natDegree < n := by
    have := natDegree_mul_le (p := (X : K[X]) ^ j) (q := gridInterpolant H)
    simp only [natDegree_X_pow] at this
    omega
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)

/-- The first nonzero moment of nonzero interpolated data. -/
theorem first_nonzero_moment {n : ℕ} (H : Fin (n + 1) → K)
    (hH : gridInterpolant H ≠ 0) :
    moment H (n - (gridInterpolant H).natDegree) ≠ 0 := by
  rw [moment_eq_alternatingSum]
  apply alternatingSum_ne_zero_of_natDegree_eq
  · exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hH
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hH, natDegree_X_pow]
    exact Nat.sub_add_cancel (natDegree_gridInterpolant_le H)

/-- Lemma `lem:degree-and-moments`, with strict degree inequality to handle `r = n + 1`. -/
theorem moments_vanish_iff_degree_lt {n r : ℕ} (hr : r ≤ n + 1)
    (H : Fin (n + 1) → K) :
    (∀ j < r, moment H j = 0) ↔ (gridInterpolant H).degree < (n + 1 - r : ℕ) := by
  rcases eq_or_ne (gridInterpolant H) 0 with hH | hH
  · have hvalues := (gridInterpolant_eq_zero_iff H).mp hH
    simp [hH, moment, hvalues]
  · rw [← natDegree_lt_iff_degree_lt hH]
    constructor
    · intro hm
      have hn := natDegree_gridInterpolant_le H
      have hfirst := first_nonzero_moment H hH
      by_contra hd
      exact hfirst (hm _ (by omega))
    · intro hd j hj
      exact moment_eq_zero_of_degree_add_lt H (by omega)

/-- Pairing the data with an arbitrary polynomial test. -/
def momentPairing {n : ℕ} (H : Fin (n + 1) → K) (p : K[X]) : K :=
  ∑ k : Fin (n + 1), (-1 : K) ^ k.val * (n.choose k.val : K) *
    p.eval (k.val : K) * H k

omit [CharZero K] in
theorem momentPairing_eq_sum_moments {n : ℕ} (H : Fin (n + 1) → K) (p : K[X]) :
    momentPairing H p = ∑ j ∈ range (p.natDegree + 1), p.coeff j * moment H j := by
  classical
  simp only [momentPairing, moment, p.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [CharZero K] in
/-- Vanishing monomial moments imply vanishing against every test of degree below `r`. -/
theorem momentPairing_eq_zero {n r : ℕ} (H : Fin (n + 1) → K)
    (hm : ∀ j < r, moment H j = 0) (p : K[X]) (hp : p.degree < r) :
    momentPairing H p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [momentPairing]
  · rw [momentPairing_eq_sum_moments]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hm j (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj))
      ((natDegree_lt_iff_degree_lt hp0).mpr hp)), mul_zero]

theorem signProfile_sq {n : ℕ} (F : Profile n) (i : Fin (n + 1)) :
    signProfile F i ^ 2 = 1 := by
  cases h : F i <;> norm_num [signProfile, h]

theorem interpolant_signProfile {n : ℕ} (F : Profile n) :
    gridInterpolant (signProfile F) = C 2 * interpolant F - 1 := by
  symm
  apply eq_gridInterpolant
  · apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · rw [degree_C_mul (by norm_num : (2 : ℚ) ≠ 0)]
      exact degree_gridInterpolant_lt _
    · rw [degree_one]
      exact_mod_cast Nat.zero_lt_succ n
  · intro i
    simp [signProfile]

theorem signProfile_degree_eq {n : ℕ} {F : Profile n} (hF : Nonconstant F) :
    (gridInterpolant (signProfile F)).natDegree = degree F := by
  have hd : 0 < (interpolant F).natDegree := by
    by_contra h
    have hz : (interpolant F).natDegree = 0 := by omega
    exact nonconstant_interpolant_ne_const hF _ (eq_C_of_natDegree_eq_zero hz)
  rw [interpolant_signProfile, natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0)
  · rw [natDegree_one, natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0)]
    exact hd

/-- The exact deficit-to-moments reduction used throughout the main proof. -/
theorem deficit_ge_iff_sign_moments {n r : ℕ} {F : Profile n}
    (hF : Nonconstant F) (hr : r ≤ n) :
    r ≤ deficit F ↔ ∀ j < r, moment (signProfile F) j = 0 := by
  rw [moments_vanish_iff_degree_lt (by omega)]
  have hn := degree_le F
  have hd := root_count_degree_lower_bound hF
  have hp : gridInterpolant (signProfile F) ≠ 0 := by
    intro hz
    have := signProfile_degree_eq hF
    simp [hz] at this
    omega
  rw [← natDegree_lt_iff_degree_lt hp, signProfile_degree_eq hF]
  unfold deficit
  omega

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

/-- Theorem `thm:one-third-degree-bound` for profiles: every nonconstant profile on `0..n` has
interpolation degree at least `n - C n^{1/3} (log n)^{2/3}`. -/
theorem one_third_log_degree_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ F : Profile n, Nonconstant F →
      (n : ℝ) - C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) ≤ degree F := by
  obtain ⟨C, hC, hb⟩ := one_third_log_bound
  refine ⟨C, hC, fun n hn F hF ↦ ?_⟩
  have h1 : (deficit F : ℝ) ≤ maxDeficit n := by exact_mod_cast deficit_le_maxDeficit hF
  have h2 : (deficit F : ℝ) + degree F = n := by exact_mod_cast deficit_add_degree F
  linarith [hb n hn]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {n : ℕ}

/-- The polynomial `∑ ε_k (n choose k) X^k`. -/
noncomputable def signedBinomialPolynomial (ε : Fin (n + 1) → ℚ) : ℚ[X] :=
  ∑ k : Fin (n + 1), C (ε k * (n.choose k.val : ℚ)) * X ^ k.val

theorem coeff_signedBinomialPolynomial (ε : Fin (n + 1) → ℚ) (j : Fin (n + 1)) :
    (signedBinomialPolynomial ε).coeff j.val = ε j * (n.choose j.val : ℚ) := by
  simp only [signedBinomialPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    exact ite_eq_right fun he ↦ hk (Fin.ext he.symm)
  · simp

theorem signedBinomialPolynomial_ne_zero {ε : Fin (n + 1) → ℚ} (hε : ∀ k, ε k ≠ 0) :
    signedBinomialPolynomial ε ≠ 0 := by
  intro hz
  have hc := coeff_signedBinomialPolynomial ε 0
  simp only [hz, coeff_zero, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hc
  exact hε 0 hc.symm

theorem eval_iterate_derivative_signedBinomialPolynomial (ε : Fin (n + 1) → ℚ) (m : ℕ) :
    (derivative^[m] (signedBinomialPolynomial ε)).eval 1 =
      ∑ k : Fin (n + 1), ε k * (n.choose k.val : ℚ) *
        (descPochhammer ℚ m).eval (k.val : ℚ) := by
  simp only [signedBinomialPolynomial, iterate_derivative_sum, iterate_derivative_C_mul,
    iterate_derivative_X_pow_eq_natCast_mul, eval_finsetSum, eval_mul, eval_C, eval_natCast,
    eval_pow, eval_X, one_pow, mul_one, descPochhammer_eval_eq_descFactorial]

/-- Iterated derivatives at one are falling factorial moment pairings. -/
theorem eval_iterate_derivative_eq_momentPairing (H : Fin (n + 1) → ℚ) (m : ℕ) :
    (derivative^[m] (signedBinomialPolynomial fun k ↦ (-1 : ℚ) ^ k.val * H k)).eval 1 =
      momentPairing H (descPochhammer ℚ m) := by
  rw [eval_iterate_derivative_signedBinomialPolynomial]
  simp only [momentPairing]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem degree_descPochhammer (m : ℕ) : (descPochhammer ℚ m).degree = m := by
  rw [degree_eq_natDegree (monic_descPochhammer ℚ m).ne_zero, descPochhammer_natDegree]

/-- Falling factorial moments span the same space as monomial moments. -/
theorem moments_vanish_of_descPochhammer {H : Fin (n + 1) → ℚ} {r : ℕ}
    (h : ∀ m < r, momentPairing H (descPochhammer ℚ m) = 0) :
    ∀ j < r, moment H j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hm : ∀ i < j, moment H i = 0 := fun i hi ↦ ih i hi (hi.trans hj)
    have hdeg : ((X : ℚ[X]) ^ j - descPochhammer ℚ j).degree < j := by
      have hlt := degree_sub_lt_left (p := (X : ℚ[X]) ^ j) (q := descPochhammer ℚ j)
        (by rw [degree_X_pow, degree_descPochhammer])
        (pow_ne_zero _ X_ne_zero)
        (by rw [(monic_X_pow j).leadingCoeff, (monic_descPochhammer ℚ j).leadingCoeff])
      rwa [degree_X_pow] at hlt
    have hzero := momentPairing_eq_zero H hm _ hdeg
    have hsplit : momentPairing H ((X : ℚ[X]) ^ j - descPochhammer ℚ j) =
        moment H j - momentPairing H (descPochhammer ℚ j) := by
      simp only [momentPairing, moment, eval_sub, eval_pow, eval_X, mul_sub, sub_mul,
        Finset.sum_sub_distrib]
    rw [hsplit, h j hj, sub_zero] at hzero
    exact hzero

/-- The order of vanishing at one equals the deficit. -/
theorem rootMultiplicity_one_eq_deficit {F : Profile n} (hF : Nonconstant F) :
    (signedBinomialPolynomial fun k ↦ (-1 : ℚ) ^ k.val * signProfile F k).rootMultiplicity 1 =
      deficit F := by
  set P := signedBinomialPolynomial fun k ↦ (-1 : ℚ) ^ k.val * signProfile F k with hPdef
  have hP : P ≠ 0 := by
    apply signedBinomialPolynomial_ne_zero
    intro k
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    intro hz
    have hs := signProfile_sq F k
    rw [hz] at hs
    norm_num at hs
  have hadd := deficit_add_degree F
  have hdeg := root_count_degree_lower_bound hF
  apply le_antisymm
  · set r := P.rootMultiplicity 1 with hr
    have hm : ∀ j < r, moment (signProfile F) j = 0 := by
      apply moments_vanish_of_descPochhammer
      intro m hm
      rw [← eval_iterate_derivative_eq_momentPairing]
      exact isRoot_iterate_derivative_of_lt_rootMultiplicity hm
    have hmin : min r n ≤ deficit F :=
      (deficit_ge_iff_sign_moments hF (min_le_right r n)).mpr
        fun j hj ↦ hm j (lt_of_lt_of_le hj (min_le_left r n))
    omega
  · have hm := (deficit_ge_iff_sign_moments hF (r := deficit F) (by omega)).mp le_rfl
    by_cases hd : deficit F = 0
    · omega
    · have hlt : deficit F - 1 < P.rootMultiplicity 1 := by
        apply (lt_rootMultiplicity_iff_isRoot_iterate_derivative hP).mpr
        intro m hm'
        rw [IsRoot, hPdef, eval_iterate_derivative_eq_momentPairing]
        apply momentPairing_eq_zero _ hm
        rw [degree_descPochhammer]
        exact_mod_cast (by omega : m < deficit F)
      omega

/-- The profile recording the signs `(-1)^k ε_k`. -/
noncomputable def profileOfSigns (ε : Fin (n + 1) → ℚ) : Profile n :=
  fun k ↦ decide ((-1 : ℚ) ^ k.val * ε k = 1)

theorem signProfile_profileOfSigns {ε : Fin (n + 1) → ℚ} (hε : ∀ k, ε k = -1 ∨ ε k = 1)
    (k : Fin (n + 1)) : signProfile (profileOfSigns ε) k = (-1 : ℚ) ^ k.val * ε k := by
  unfold signProfile profileOfSigns
  rcases neg_one_pow_eq_or ℚ k.val with hs | hs <;> rcases hε k with he | he <;>
    norm_num [hs, he, boolValue]

theorem nonconstant_profileOfSigns {ε : Fin (n + 1) → ℚ} (hε : ∀ k, ε k = -1 ∨ ε k = 1)
    (hne : ε ≠ fun k ↦ (-1 : ℚ) ^ k.val) (hne' : ε ≠ fun k ↦ -(-1 : ℚ) ^ k.val) :
    Nonconstant (profileOfSigns ε) := by
  by_contra hc
  simp only [Nonconstant, not_exists, not_not] at hc
  have hsq (k : Fin (n + 1)) : (-1 : ℚ) ^ k.val * (-1 : ℚ) ^ k.val = 1 := by
    rw [← mul_pow]; norm_num
  have hvalue (k : Fin (n + 1)) :
      (-1 : ℚ) ^ k.val * ε k = signProfile (profileOfSigns ε) 0 := by
    rw [← signProfile_profileOfSigns hε k]
    simp only [signProfile, hc k 0]
  have hcases : signProfile (profileOfSigns ε) 0 = 1 ∨ signProfile (profileOfSigns ε) 0 = -1 :=
    sq_eq_one_iff.mp (signProfile_sq (profileOfSigns ε) 0)
  rcases hcases with hp | hm
  · apply hne
    funext k
    have hv := hvalue k
    rw [hp] at hv
    calc
      ε k = (-1 : ℚ) ^ k.val * ((-1 : ℚ) ^ k.val * ε k) := by rw [← mul_assoc, hsq, one_mul]
      _ = _ := by rw [hv, mul_one]
  · apply hne'
    funext k
    have hv := hvalue k
    rw [hm] at hv
    calc
      ε k = (-1 : ℚ) ^ k.val * ((-1 : ℚ) ^ k.val * ε k) := by rw [← mul_assoc, hsq, one_mul]
      _ = _ := by rw [hv]; ring

/-- Corollary `cor:zeros-at-one`. -/
theorem rootMultiplicity_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : Fin (n + 1) → ℚ,
      (∀ k, ε k = -1 ∨ ε k = 1) →
      ε ≠ (fun k ↦ (-1 : ℚ) ^ k.val) →
      ε ≠ (fun k ↦ -(-1 : ℚ) ^ k.val) →
      ((signedBinomialPolynomial ε).rootMultiplicity 1 : ℝ) ≤
        C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, hdeg⟩ := one_third_log_degree_bound
  refine ⟨C, hC, ?_⟩
  intro n hn ε hε hne hne'
  have hF := nonconstant_profileOfSigns hε hne hne'
  have hP : (fun k : Fin (n + 1) ↦ (-1 : ℚ) ^ k.val * signProfile (profileOfSigns ε) k) = ε := by
    funext k
    rw [signProfile_profileOfSigns hε k, ← mul_assoc, ← mul_pow]
    norm_num
  have he := rootMultiplicity_one_eq_deficit hF
  rw [hP] at he
  rw [he]
  have hb := hdeg n hn _ hF
  have hadd : (deficit (profileOfSigns ε) : ℝ) + degree (profileOfSigns ε) = n := by
    exact_mod_cast deficit_add_degree (profileOfSigns ε)
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

namespace Paper

open Polynomial Finset Filter

/-- The alternating signs give `(1 - z)^n`. -/
theorem signedBinomialPolynomial_alternating (n : ℕ) :
    signedBinomialPolynomial (n := n) (fun k ↦ (-1 : ℚ) ^ k.val) = (1 - X) ^ n := by
  rw [signedBinomialPolynomial, sub_eq_neg_add, add_pow,
    Fin.sum_univ_eq_sum_range (fun k ↦ C ((-1 : ℚ) ^ k * (n.choose k : ℚ)) * X ^ k)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow (X : ℚ[X]) k]
  simp only [one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

theorem signedBinomialPolynomial_neg_alternating (n : ℕ) :
    signedBinomialPolynomial (n := n) (fun k ↦ -(-1 : ℚ) ^ k.val) = -(1 - X) ^ n := by
  rw [← signedBinomialPolynomial_alternating, signedBinomialPolynomial, signedBinomialPolynomial,
    ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [neg_mul, map_neg]

/-- Corollary `cor:zeros-at-one`. There is an absolute constant `C > 0` such that, for every
positive integer `n` and signs `ε_0, …, ε_n ∈ {-1, 1}`, if
`p_ε(z) = ∑_k ε_k (n choose k) z^k ≠ ±(1 - z)^n`, then its order of vanishing at `z = 1` is at
most `C n^{1/3} (log n)^{2/3}`. -/
theorem zeros_at_one :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : Fin (n + 1) → ℚ, (∀ k, ε k = -1 ∨ ε k = 1) →
      signedBinomialPolynomial ε ≠ (1 - X) ^ n → signedBinomialPolynomial ε ≠ -(1 - X) ^ n →
      ((signedBinomialPolynomial ε).rootMultiplicity 1 : ℝ) ≤
        C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, h⟩ := rootMultiplicity_one_le
  refine ⟨C, hC, fun n hn ε hε h1 h2 ↦ h n hn ε hε ?_ ?_⟩
  · rintro rfl
    exact h1 (signedBinomialPolynomial_alternating n)
  · rintro rfl
    exact h2 (signedBinomialPolynomial_neg_alternating n)

end Paper

end SymBoolFunc

end

section

namespace SymBoolDeficit.Bridge

open Finset Polynomial

theorem corollary_1_5__sol :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℕ → ℤ, (∀ k, k ≤ n → ε k = 1 ∨ ε k = -1) →
      ∀ p : ℝ[X], p = ∑ k ∈ range (n + 1), monomial k ((ε k : ℝ) * (n.choose k : ℝ)) →
      p ≠ (1 - X) ^ n → p ≠ -(1 - X) ^ n →
      (p.rootMultiplicity 1 : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, h⟩ := SymBoolFunc.Paper.zeros_at_one
  refine ⟨C, hC, fun n hn ε hε p hp h1 h2 ↦ ?_⟩
  set e : Fin (n + 1) → ℚ := fun k ↦ (ε k.val : ℚ)
  have hmap : p = (SymBoolFunc.signedBinomialPolynomial e).map (algebraMap ℚ ℝ) := by
    rw [hp, SymBoolFunc.signedBinomialPolynomial, Polynomial.map_sum,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ monomial k ((ε k : ℝ) * (n.choose k : ℝ)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [e]
  have he : ∀ k, e k = -1 ∨ e k = 1 := fun k ↦ by
    rcases hε k.val (Nat.lt_succ_iff.mp k.isLt) with h | h <;> simp [e, h]
  have hinj : Function.Injective (algebraMap ℚ ℝ) := (algebraMap ℚ ℝ).injective
  have h1' : SymBoolFunc.signedBinomialPolynomial e ≠ (1 - X) ^ n := fun hq ↦
    h1 (by rw [hmap, hq]; simp)
  have h2' : SymBoolFunc.signedBinomialPolynomial e ≠ -(1 - X) ^ n := fun hq ↦
    h2 (by rw [hmap, hq]; simp)
  have hroot : p.rootMultiplicity 1 = (SymBoolFunc.signedBinomialPolynomial e).rootMultiplicity 1 := by
    rw [hmap, ← map_one (algebraMap ℚ ℝ),
      ← Polynomial.eq_rootMultiplicity_map hinj]
  rw [hroot]
  exact h n hn e he h1' h2'

end SymBoolDeficit.Bridge

end

theorem solution : type_of% @SymBoolDeficit.Bridge.corollary_1_5__sol := @SymBoolDeficit.Bridge.corollary_1_5__sol

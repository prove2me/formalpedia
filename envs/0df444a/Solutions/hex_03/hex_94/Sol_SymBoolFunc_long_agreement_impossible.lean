-- Prove2me | solution 1 for SymBoolFunc.long_agreement_impossible
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:08:18.741999+00:00
-- url     : https://prove2.me/submissions/13f66787-fb28-4726-95e3-010111b50189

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
import Theorems.hex_cd.hex_c3.Thm_SymBoolFunc_const_of_periodic_agreement
import Theorems.hex_69.hex_4a.Thm_SymBoolFunc_defect_angle_range
import Theorems.hex_35.hex_18.Thm_SymBoolFunc_dvd_X_pow_sub_one_of_empty_arc
import Theorems.hex_29.hex_2b.Thm_SymBoolFunc_endpoint_test_nonzero
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_7b.hex_58.Thm_SymBoolFunc_geomTailPoly_basic
import Theorems.hex_a4.hex_16.Thm_SymBoolFunc_hankel_count_constant
import Theorems.hex_84.hex_22.Thm_SymBoolFunc_long_agreement_cyclotomic
import Theorems.hex_db.hex_27.Thm_SymBoolFunc_period_difference_moments
import Theorems.hex_95.hex_30.Thm_SymBoolFunc_root_count
import Theorems.hex_6e.hex_65.Thm_SymBoolFunc_roots_near_minus_one

section

theorem dite_eq_right {α : Sort*} {p : Prop} [Decidable p] {x : p → α} {y : ¬p → α} (h : ¬p) :
    dite p x y = y h := dif_neg h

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

/-- Mapping the coefficient field commutes with the moment functional. -/
theorem map_moment {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {n : ℕ} (H : Fin (n + 1) → K) (j : ℕ) :
    φ (moment H j) = moment (fun k ↦ φ (H k)) j := by
  simp [moment]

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

open Polynomial Finset Filter Metric Set
open scoped Topology

theorem complex_sign_moments {n r : ℕ} {F : Profile n} (hF : Nonconstant F)
    (hr : r ≤ deficit F) : ∀ j < r, moment (fun k ↦ (signProfile F k : ℂ)) j = 0 := by
  have hrn : r ≤ n := hr.trans (Nat.sub_le _ _)
  intro j hj
  have hm := (deficit_ge_iff_sign_moments hF hrn).mp hr j hj
  have hc := congrArg (Rat.castHom ℂ) hm
  simpa only [map_moment, map_zero, Rat.coe_castHom] using hc

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

/-- Equation `eq:vanishing-moments`: if a nonconstant profile has deficit at least `r`, every
test of degree below `r` pairs to zero with its sign word. -/
theorem testPairing_signWord_eq_zero {n r : ℕ} {F : Profile n} (hF : Nonconstant F)
    (hdef : r ≤ deficit F) {f : ℂ[X]} (hf : f.degree < r) :
    testPairing n f (fun k ↦ (signWord F k : ℂ)) = 0 := by
  have hm := complex_sign_moments hF hdef
  have hg : (f.comp (C (n : ℂ) - C 2 * X)).degree < r := by
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    have hlin : (C (n : ℂ) - C 2 * X).natDegree = 1 := by compute_degree!
    have hc : f.comp (C (n : ℂ) - C 2 * X) ≠ 0 := by
      intro h
      have := congrArg natDegree h
      rw [natDegree_comp, hlin, mul_one, natDegree_zero] at this
      have hf' : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero this
      rw [hf', C_comp] at h
      rw [hf', C_eq_zero.mp h, C_0] at hf0
      exact hf0 rfl
    rw [degree_eq_natDegree hc, natDegree_comp, hlin, mul_one, ← degree_eq_natDegree hf0]
    exact hf
  have h := momentPairing_eq_zero _ hm _ hg
  rw [← h, testPairing, momentPairing, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  have hk : (0 : ℤ) ≤ (k.val : ℤ) ∧ ((k.val : ℤ)).toNat ≤ n := ⟨by omega, by simp; omega⟩
  simp only [eval_comp, eval_sub, eval_C, eval_mul, eval_X, signWord, hk, and_self, dite_true,
    signProfile]
  cases hFk : F k <;> norm_num [boolValue, hFk]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter

/-- Equation `eq:vanishing-moments` under the standing assumptions. -/
theorem Standing.vanishing {Λs : ℝ} {n : ℕ} (S : Standing Λs n) {f : Polynomial ℂ}
    (hf : f.degree < deficitScale Λs n) : testPairing n f S.Z = 0 :=
  testPairing_signWord_eq_zero S.nonconstant S.deficit_ge hf

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem recurrenceState_add_one {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) :
    recurrenceState c h0 v (k + 1) = recurrenceTupleEquiv c h0 (recurrenceState c h0 v k) := by
  simp only [recurrenceState, add_comm k (1 : ℤ), zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- Reading the first coordinate after `j` shifts reads coordinate `j` of the old state. -/
theorem recurrenceState_coordinate {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) (j : Fin (d + 1)) :
    recurrenceState c h0 v (k + j.val) 0 = recurrenceState c h0 v k j := by
  induction j using Fin.induction generalizing k with
  | zero => simp
  | @succ j ih =>
    have he : k + (j.succ.val : ℤ) = (k + 1) + (j.castSucc.val : ℤ) := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, ih, recurrenceState_add_one, recurrenceTupleEquiv_castSucc]

/-- The coefficient-vector recurrence at every integer position. -/
def TwoSidedRecurrence {d : ℕ} (y : ℤ → R) (c : Fin d → R) : Prop :=
  ∀ k : ℤ, (∑ j : Fin d, y (k + j.val) * c j) = y (k + d)

/-- The two-sided extension supplied by the reversible shift. -/
noncomputable def recurrenceExtension {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) : R :=
  recurrenceState c h0 v k 0

theorem recurrenceExtension_initial {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (j : Fin (d + 1)) :
    recurrenceExtension c h0 v j.val = v j := by
  simpa only [recurrenceExtension, zero_add, recurrenceState_zero] using
    recurrenceState_coordinate c h0 v 0 j

theorem recurrenceExtension_recurrence {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) :
    TwoSidedRecurrence (recurrenceExtension c h0 v) c := by
  intro k
  simp only [recurrenceExtension, recurrenceState_coordinate]
  rw [← recurrenceTupleEquiv_last c h0, ← recurrenceState_add_one,
    ← recurrenceState_coordinate c h0 v (k + 1) (Fin.last d)]
  congr 1
  simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
  ring

/-- The state associated with any solution follows the same reversible shift. -/
theorem TwoSidedRecurrence.state_add_one {d : ℕ} {y : ℤ → R} {c : Fin (d + 1) → R}
    (hy : TwoSidedRecurrence y c) (h0 : IsUnit (c 0)) (k : ℤ) :
    (fun j : Fin (d + 1) ↦ y (k + 1 + j.val)) =
      recurrenceTupleEquiv c h0 (fun j ↦ y (k + j.val)) := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    rw [recurrenceTupleEquiv_last, hy k]
    congr 1
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring
  | cast j =>
    rw [recurrenceTupleEquiv_castSucc]
    congr 1
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring

/-- Consecutive initial values determine every positive and negative index. -/
theorem TwoSidedRecurrence.eq_of_initial {d : ℕ} {y z : ℤ → R}
    {c : Fin (d + 1) → R} (hy : TwoSidedRecurrence y c) (hz : TwoSidedRecurrence z c)
    (h0 : IsUnit (c 0)) (hinit : ∀ j : Fin (d + 1), y j.val = z j.val) : y = z := by
  have hstate (k : ℤ) : (fun j : Fin (d + 1) ↦ y (k + j.val)) =
      (fun j : Fin (d + 1) ↦ z (k + j.val)) := by
    induction k using Int.induction_on with
    | zero => simpa only [zero_add] using funext hinit
    | succ k ih => rw [hy.state_add_one h0, hz.state_add_one h0, ih]
    | pred k ih =>
      apply (recurrenceTupleEquiv c h0).injective
      rw [← hy.state_add_one h0, ← hz.state_add_one h0]
      simpa only [sub_add_cancel] using ih
  ext k
  simpa using congrFun (hstate k) 0

theorem exists_unique_twoSidedRecurrence {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) :
    ∃! y : ℤ → R, TwoSidedRecurrence y c ∧ ∀ j : Fin (d + 1), y j.val = v j := by
  refine ⟨recurrenceExtension c h0 v,
    ⟨recurrenceExtension_recurrence c h0 v, recurrenceExtension_initial c h0 v⟩, ?_⟩
  intro y hy
  exact hy.1.eq_of_initial (recurrenceExtension_recurrence c h0 v) h0
    (fun j ↦ (hy.2 j).trans (recurrenceExtension_initial c h0 v j).symm)

/-- The actual monic polynomial and the solved coefficient-vector convention agree. -/
theorem twoSidedPolynomialRecurrence_iff {y : ℤ → R} {P : R[X]} (hP : P.Monic) :
    TwoSidedPolynomialRecurrence y P ↔
      TwoSidedRecurrence y (fun j : Fin P.natDegree ↦ -P.coeff j.val) := by
  have hsum (k : ℤ) : P.sum (fun j a ↦ y (k + j) * a) =
      (∑ j : Fin P.natDegree, y (k + j.val) * P.coeff j.val) + y (k + P.natDegree) := by
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _)
      (show P.degree < (P.natDegree + 1 : ℕ) from
        degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)),
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, coeff_natDegree, hP.leadingCoeff, mul_one]
  simp only [TwoSidedPolynomialRecurrence, TwoSidedRecurrence, hsum, mul_neg,
    Finset.sum_neg_distrib]
  exact forall_congr' (fun _ ↦ by constructor <;> intro h <;> linear_combination -h)

/-- A monic polynomial with unit constant coefficient has a unique two-sided
solution for arbitrary consecutive initial data over its coefficient ring. -/
theorem exists_unique_twoSidedPolynomialRecurrence (P : R[X]) (hP : P.Monic)
    (hdegree : 0 < P.natDegree) (hzero : IsUnit (P.coeff 0)) (v : Fin P.natDegree → R) :
    ∃! y : ℤ → R, TwoSidedPolynomialRecurrence y P ∧
      ∀ j : Fin P.natDegree, y j.val = v j := by
  generalize hd : P.natDegree = d at v ⊢
  cases d with
  | zero => omega
  | succ d =>
    let c : Fin (d + 1) → R := fun j ↦ -P.coeff j.val
    have h0 : IsUnit (c 0) := hzero.neg
    have hiff (y : ℤ → R) : TwoSidedPolynomialRecurrence y P ↔ TwoSidedRecurrence y c := by
      have h := twoSidedPolynomialRecurrence_iff (y := y) hP
      rw [hd] at h
      exact h
    simpa only [hiff] using exists_unique_twoSidedRecurrence c h0 v

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

theorem TwoSidedPolynomialRecurrence.mul_left {P : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (Q : K[X]) :
    TwoSidedPolynomialRecurrence y (Q * P) := by
  rw [twoSidedPolynomialRecurrence_iff_aeval] at hy ⊢
  rw [map_mul, Module.End.mul_apply, hy, map_zero]

theorem TwoSidedPolynomialRecurrence.of_dvd {P Q : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (hPQ : P ∣ Q) :
    TwoSidedPolynomialRecurrence y Q := by
  obtain ⟨A, rfl⟩ := hPQ
  simpa only [mul_comm P A] using hy.mul_left A

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A solution of a regular monic recurrence vanishing at `deg P` consecutive integers is zero. -/
theorem TwoSidedPolynomialRecurrence.eq_zero_of_consecutive {P : K[X]} (hP : P.Monic)
    (h0 : P.coeff 0 ≠ 0) {w : ℤ → K} (hw : TwoSidedPolynomialRecurrence w P) (k : ℤ)
    (hz : ∀ i : ℕ, i < P.natDegree → w (k + i) = 0) : w = 0 := by
  by_cases hd : P.natDegree = 0
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP hd
    funext m
    have := hw m
    rw [hP1, show (1 : K[X]) = C 1 from C_1.symm, Polynomial.sum_C_index] at this
    · simpa using this
    · simp
  have hshift : TwoSidedPolynomialRecurrence (fun m ↦ w (k + m)) P := by
    intro m
    have := hw (k + m)
    simpa only [add_assoc] using this
  obtain ⟨z, _, huniq⟩ := exists_unique_twoSidedPolynomialRecurrence P hP
    (Nat.pos_of_ne_zero hd) (isUnit_iff_ne_zero.mpr h0) (fun _ ↦ 0)
  have h1 := huniq (fun m ↦ w (k + m)) ⟨hshift, fun j ↦ hz j.val j.isLt⟩
  have h2 := huniq 0 ⟨fun m ↦ by simp [Polynomial.sum_def], fun _ ↦ rfl⟩
  funext m
  have := congrFun (h1.trans h2.symm) (m - k)
  simpa using this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Filter

theorem centralDegreeConstant_pos : 0 < centralDegreeConstant := by
  unfold centralDegreeConstant
  positivity

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem signWord_eq_one_or {n : ℕ} (F : Profile n) {k : ℤ} (h0 : 0 ≤ k) (hn : k ≤ n) :
    signWord F k = 1 ∨ signWord F k = -1 := by
  have hk : 0 ≤ k ∧ k.toNat ≤ n := ⟨h0, by omega⟩
  simp only [signWord, hk, and_self, dite_true]
  cases F ⟨k.toNat, by omega⟩ <;> simp [boolValue]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem Lend_eq : Lend = 2000 := by unfold Lend; rfl

theorem qZero_pos : 0 < qZero := by unfold qZero; norm_num
theorem qZero_lt_one : qZero < 1 := by unfold qZero; norm_num

theorem natDegree_endTestPoly (t u : ℕ) : (endTestPoly t u).natDegree ≤ 2 * Lend + 1 := by
  unfold endTestPoly
  refine (natDegree_mul_le).trans ?_
  have h1 : ((geomTailPoly Lend qZero).comp (C (t : ℂ) - X)).natDegree ≤ Lend := by
    refine (natDegree_comp_le).trans ?_
    rw [(geomTailPoly_basic Lend qZero_pos qZero_lt_one).1]
    have : (C (t : ℂ) - X).natDegree ≤ 1 := by compute_degree
    nlinarith
  have h2 : ((1 + (C (t : ℂ) - X) * C ((u : ℂ)⁻¹)) ^ (Lend + 1)).natDegree ≤ Lend + 1 := by
    refine (natDegree_pow_le).trans ?_
    have : (1 + (C (t : ℂ) - X) * C ((u : ℂ)⁻¹)).natDegree ≤ 1 := by compute_degree
    nlinarith
  omega

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

theorem CHank_pos : 0 < CHank := (Classical.epsilon_spec hankel_count_constant).1

theorem card_filter_mono {α : Type*} {s : Multiset α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x ∈ s, p x → q x) :
    Multiset.card (s.filter p) ≤ Multiset.card (s.filter q) := by
  have : s.filter p = s.filter (fun x ↦ p x ∧ q x) :=
    Multiset.filter_congr fun x hx ↦ ⟨fun hp ↦ ⟨hp, h x hx hp⟩, And.left⟩
  rw [this]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun x hx ↦ hx.2)

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

theorem coeff_X_sub_one_pow (d i : ℕ) :
    ((X - 1 : ℚ[X]) ^ d).coeff i = (-1 : ℚ) ^ (d - i) * d.choose i := by
  rw [show (X - 1 : ℚ[X]) = X + C (-1) by simp [sub_eq_add_neg], coeff_X_add_C_pow]

theorem recurrence_X_sub_one_pow_iff (w : ℤ → ℚ) (d : ℕ) :
    TwoSidedPolynomialRecurrence w ((X - 1) ^ d) ↔
      ∀ k : ℤ, ∑ i ∈ range (d + 1), (-1 : ℚ) ^ (d - i) * d.choose i * w (k + i) = 0 := by
  have hdeg : ((X - 1 : ℚ[X]) ^ d).natDegree < d + 1 := by
    rw [natDegree_pow, show (X - 1 : ℚ[X]) = X - C 1 by simp, natDegree_X_sub_C]; omega
  unfold TwoSidedPolynomialRecurrence
  refine forall_congr' fun k ↦ ?_
  rw [sum_over_range' _ (fun _ ↦ mul_zero _) _ hdeg]
  simp_rw [coeff_X_sub_one_pow]
  constructor <;> intro h <;> (rw [← h]; exact sum_congr rfl fun i _ ↦ by ring)

/-- Polynomial values satisfy `(S - 1)^d = 0` when the degree is below `d`. -/
theorem recurrence_polynomial_eval {g : ℚ[X]} {d : ℕ} (hg : g.natDegree < d) :
    TwoSidedPolynomialRecurrence (fun j : ℤ ↦ g.eval (j : ℚ)) ((X - 1) ^ d) := by
  rw [recurrence_X_sub_one_pow_iff]
  intro k
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hg) (k : ℚ)
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h
  rw [← h]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- A sequence with `(S - 1)^d w = 0` is a polynomial of degree below `d`. -/
theorem exists_poly_of_recurrence {w : ℤ → ℚ} {d : ℕ} (hd : 1 ≤ d)
    (hw : TwoSidedPolynomialRecurrence w ((X - 1) ^ d)) :
    ∃ g : ℚ[X], g.natDegree < d ∧ ∀ j : ℤ, w j = g.eval (j : ℚ) := by
  classical
  set s : Finset ℕ := range d with hs
  set v : ℕ → ℚ := fun i ↦ (i : ℚ) with hv
  have hinj : Set.InjOn v s := fun a _ b _ h ↦ by simpa [hv] using h
  set g := Lagrange.interpolate s v (fun i ↦ w i) with hg
  have hgdeg : g.natDegree < d := by
    have h := Lagrange.degree_interpolate_lt (fun i : ℕ ↦ w i) hinj
    rw [card_range] at h
    rcases eq_or_ne g 0 with h0 | h0
    · rw [h0, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt h0).mpr h
  refine ⟨g, hgdeg, ?_⟩
  have hdiff : TwoSidedPolynomialRecurrence (fun j ↦ w j - g.eval (j : ℚ)) ((X - 1) ^ d) := by
    rw [recurrence_X_sub_one_pow_iff] at hw ⊢
    have hp := (recurrence_X_sub_one_pow_iff _ d).mp (recurrence_polynomial_eval hgdeg)
    intro k
    simp only [mul_sub, sum_sub_distrib, hw k, hp k, sub_self]
  have hX1 : (X - 1 : ℚ[X]) = X - C 1 := by simp
  have hmon : ((X - 1 : ℚ[X]) ^ d).Monic := by rw [hX1]; exact (monic_X_sub_C 1).pow d
  have h0 : ((X - 1 : ℚ[X]) ^ d).coeff 0 ≠ 0 := by rw [coeff_X_sub_one_pow]; simp
  have hdegd : ((X - 1 : ℚ[X]) ^ d).natDegree = d := by
    rw [natDegree_pow, hX1, natDegree_X_sub_C, mul_one]
  have hz : (fun j ↦ w j - g.eval (j : ℚ)) = 0 := by
    refine hdiff.eq_zero_of_consecutive hmon h0 0 fun i hi ↦ ?_
    rw [hdegd] at hi
    have := Lagrange.eval_interpolate_at_node (fun i : ℕ ↦ w i) hinj (mem_range.mpr hi)
    simp only [zero_add, Int.cast_natCast]
    rw [← hg] at this
    exact sub_eq_zero.mpr this.symm
  intro j
  have := congrFun hz j
  simpa [sub_eq_zero] using this

theorem recurrence_subseq {y : ℤ → ℚ} {Q : ℕ} {p : ℚ[X]}
    (hy : TwoSidedPolynomialRecurrence y (expand ℚ Q p)) (s : ℤ) :
    TwoSidedPolynomialRecurrence (fun j : ℤ ↦ y (s + Q * j)) p := by
  rw [twoSidedPolynomialRecurrence_iff_aeval] at hy ⊢
  rw [expand_aeval] at hy
  funext j
  have h := congrFun hy (s + Q * j)
  rw [aeval_eq_sum_range] at h ⊢
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Finset.sum_apply] at h ⊢
  rw [← h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, sequenceShift_pow_apply, sequenceShift_pow_apply]
  congr 2
  push_cast
  ring

/-- A sequence with `(S - 1)^d w = 0` taking values `±1` on `2d` consecutive integers is
constant. -/
theorem const_of_recurrence_signs {w : ℤ → ℚ} {d : ℕ} (hd : 1 ≤ d)
    (hw : TwoSidedPolynomialRecurrence w ((X - 1) ^ d)) (a : ℤ)
    (hsign : ∀ i : ℕ, i < 2 * d → w (a + i) = 1 ∨ w (a + i) = -1) : ∀ j, w j = w a := by
  obtain ⟨g, hgd, hgw⟩ := exists_poly_of_recurrence hd hw
  have hp : g ^ 2 - 1 = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (g ^ 2 - 1)
      (f := fun i : Fin (2 * d) ↦ ((a + i : ℤ) : ℚ)) (fun i₁ i₂ h ↦ ?_) (fun i ↦ ?_) ?_
    · simp only [Int.cast_add, Int.cast_natCast, add_right_inj, Nat.cast_inj] at h
      exact Fin.ext h
    · simp only [eval_sub, eval_pow, eval_one]
      rw [← hgw]
      rcases hsign i i.isLt with h | h <;> rw [h] <;> norm_num
    · rw [Fintype.card_fin]
      calc (g ^ 2 - 1).natDegree ≤ max (g ^ 2).natDegree (1 : ℚ[X]).natDegree :=
            natDegree_sub_le _ _
        _ ≤ 2 * (d - 1) := by
            rw [natDegree_one, natDegree_pow]
            exact max_le (by omega) (Nat.zero_le _)
        _ < 2 * d := by omega
  have hg2 : g ^ 2 = 1 := sub_eq_zero.mp hp
  have hdeg0 : g.natDegree = 0 := by
    have := congrArg natDegree hg2
    rw [natDegree_pow, natDegree_one] at this
    omega
  rw [natDegree_eq_zero] at hdeg0
  obtain ⟨c, hc⟩ := hdeg0
  intro j
  rw [hgw j, hgw a, ← hc, eval_C, eval_C]

/-- A sequence annihilated by `(S^Q - 1)^d` with values `±1` on `Q (2d+1)` consecutive integers
is `Q`-periodic. -/
theorem periodic_of_signs {y : ℤ → ℚ} {Q d : ℕ} (hQ : 0 < Q) (hd : 1 ≤ d)
    (hy : TwoSidedPolynomialRecurrence y ((X ^ Q - 1) ^ d)) (b : ℤ) (L : ℕ)
    (hL : Q * (2 * d + 1) ≤ L) (hsign : ∀ i : ℕ, i < L → y (b + i) = 1 ∨ y (b + i) = -1) :
    ∀ k : ℤ, y (k + Q) = y k := by
  have hexp : (X ^ Q - 1 : ℚ[X]) ^ d = expand ℚ Q ((X - 1) ^ d) := by
    rw [map_pow, map_sub, expand_X, map_one]
  rw [hexp] at hy
  intro k
  set w : ℤ → ℚ := fun j ↦ y (k + Q * j) with hw
  have hrec := recurrence_subseq hy k
  set a : ℤ := -((k - b) / Q) with ha
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hmod := Int.emod_def (k - b) Q
  have hr0 : 0 ≤ (k - b) % Q := Int.emod_nonneg _ hQz.ne'
  have hrQ : (k - b) % Q < Q := Int.emod_lt_of_pos _ hQz
  have hka : k + Q * a = b + (k - b) % Q := by rw [ha]; linarith
  have hsign' : ∀ i : ℕ, i < 2 * d → w (a + i) = 1 ∨ w (a + i) = -1 := by
    intro i hi
    have hidx : k + Q * (a + i) = b + (((k - b) % Q + Q * i).toNat : ℕ) := by
      rw [Int.toNat_of_nonneg (by positivity)]; linarith
    simp only [hw]
    rw [hidx]
    apply hsign
    have : (k - b) % Q + Q * i < L := by
      have hL' : (Q : ℤ) * (2 * d + 1) ≤ L := by exact_mod_cast hL
      have hi' : (i : ℤ) + 1 ≤ 2 * d := by exact_mod_cast hi
      nlinarith
    exact (Int.toNat_lt (add_nonneg hr0 (by positivity))).mpr this
  have hconst := const_of_recurrence_signs hd hrec a hsign'
  have h1 := hconst 1
  have h0 := hconst 0
  simp only [mul_one, mul_zero, add_zero] at h1 h0
  rw [h1, h0]

/-- A positive integer divisible by every `q ≤ 4825`, for instance `lcm(1, …, 4825)`. -/
theorem exists_period_constant : ∃ Q₀ : ℕ, 0 < Q₀ ∧ ∀ q : ℕ, 1 ≤ q → q ≤ 4825 → q ∣ Q₀ :=
  ⟨(Finset.Icc 1 4825).lcm id,
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun q hq ↦ by
      have := (Finset.mem_Icc.mp hq).1; simp; omega),
    fun _ h1 h2 ↦ Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ}

/-- `ℓ^{15} = o(n)`. -/
theorem eventually_mul_ellOf_pow_le {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * ellOf n ^ 15 ≤ n := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 15)).comp_tendsto
    (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [h.def (c := 1 / (2 * K)) (by positivity), eventually_ge_atTop 3] with n hn hn3
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hl : 0 ≤ Real.log ((n : ℝ) + 3) := Real.log_nonneg (by linarith)
  simp only [Function.comp_apply, id, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (pow_nonneg hl _), abs_of_nonneg (by linarith)] at hn
  rw [ellOf]
  have h2 : K * Real.log ((n : ℝ) + 3) ^ 15 ≤ K * (1 / (2 * K) * ((n : ℝ) + 3)) :=
    mul_le_mul_of_nonneg_left hn hK.le
  have e : K * (1 / (2 * K) * ((n : ℝ) + 3)) = ((n : ℝ) + 3) / 2 := by field_simp
  linarith

/-- `K M² ℓ⁵ ≤ n` from `M³ ≤ n` and `K³ ℓ^{15} ≤ n`. -/
theorem mul_sq_mul_pow_five_le {K M ℓ n : ℝ} (hM : 0 ≤ M)
    (hM3 : M ^ 3 ≤ n) (hell : K ^ 3 * ℓ ^ 15 ≤ n) : K * M ^ 2 * ℓ ^ 5 ≤ n := by
  have hn : 0 ≤ n := le_trans (by positivity) hM3
  refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hn ?_
  have h2 : (M ^ 3) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hM3 2
  calc (K * M ^ 2 * ℓ ^ 5) ^ 3 = (K ^ 3 * ℓ ^ 15) * (M ^ 3) ^ 2 := by ring
    _ ≤ n * n ^ 2 := mul_le_mul hell h2 (by positivity) hn
    _ = n ^ 3 := by ring

/-- `T ≤ M` from `n ≤ 4 M³ Λ ℓ`, `Λ ≤ 6 Λ_*` and `48 Λ_* T³ ℓ^{15} ≤ n`. -/
theorem le_of_scale_lower {M ℓ n Λs Λ T : ℝ} (hΛs : 0 < Λs) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hℓ : 1 ≤ ℓ) (hΛ : Λ ≤ 6 * Λs) (hnM : n ≤ 4 * M ^ 3 * (Λ * ℓ))
    (hell : 48 * Λs * T ^ 3 * ℓ ^ 15 ≤ n) : T ≤ M := by
  have hℓ15 : ℓ ≤ ℓ ^ 15 := le_self_pow₀ hℓ (by norm_num)
  have h1 : 48 * Λs * T ^ 3 * ℓ ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left hℓ15 (by positivity)) hell
  have h2 : 4 * M ^ 3 * (Λ * ℓ) ≤ 4 * M ^ 3 * (6 * Λs * ℓ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΛ (by linarith)) (by positivity)
  have h3 : (2 * T ^ 3) * (24 * Λs * ℓ) ≤ M ^ 3 * (24 * Λs * ℓ) := by nlinarith
  have h4 : 2 * T ^ 3 ≤ M ^ 3 := le_of_mul_le_mul_right h3 (by positivity)
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hM (by nlinarith [pow_nonneg hT 3])

/-- The threshold of `cor:long-agreement-cyclotomic` on a block of length `n/128 - 1`. -/
theorem cyc_threshold {CV CD d M n : ℝ} (hCV : 0 < CV) (hCD : 0 < CD) (hd : 1 ≤ d)
    (hdM : d ≤ CD * M ^ 2 * Real.log (n + 3)) (hM : 1 ≤ M) (hM3 : M ^ 3 ≤ n)
    (h6 : 6 * CD * Real.log (n + 3) ≤ n)
    (hK : 16 * CV * CD * M ^ 2 * Real.log (n + 3) ^ 5 ≤ n / 128 - 1) :
    CV * d * Real.log (2 * d) * Real.log (6 * d) ^ 3 ≤ n / 128 - 1 := by
  have hn : 1 ≤ n := le_trans (one_le_pow₀ hM) hM3
  generalize hℓ : Real.log (n + 3) = ℓ at hdM h6 hK
  have hℓ0 : 0 ≤ ℓ := by rw [← hℓ]; exact Real.log_nonneg (by linarith)
  have hM2 : M ^ 2 ≤ n := le_trans (pow_le_pow_right₀ hM (by norm_num)) hM3
  have h6d : 6 * d ≤ (n + 3) ^ 2 := by
    have : 6 * (CD * M ^ 2 * ℓ) = M ^ 2 * (6 * CD * ℓ) := by ring
    have h7 : M ^ 2 * (6 * CD * ℓ) ≤ n * n := mul_le_mul hM2 h6 (by positivity) (by linarith)
    nlinarith
  have hl6 : Real.log (6 * d) ≤ 2 * ℓ := by
    have := Real.log_le_log (by linarith) h6d
    rwa [Real.log_pow, hℓ, Nat.cast_ofNat] at this
  have hl26 : Real.log (2 * d) ≤ Real.log (6 * d) := Real.log_le_log (by linarith) (by linarith)
  have hl2 : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by linarith)
  have hl6' : 0 ≤ Real.log (6 * d) := hl2.trans hl26
  have a1 : CV * d ≤ CV * (CD * M ^ 2 * ℓ) := mul_le_mul_of_nonneg_left hdM hCV.le
  have a2 : Real.log (2 * d) * Real.log (6 * d) ^ 3 ≤ (2 * ℓ) * (2 * ℓ) ^ 3 :=
    mul_le_mul (hl26.trans hl6) (pow_le_pow_left₀ hl6' hl6 3) (by positivity) (by positivity)
  calc CV * d * Real.log (2 * d) * Real.log (6 * d) ^ 3 =
        (CV * d) * (Real.log (2 * d) * Real.log (6 * d) ^ 3) := by ring
    _ ≤ (CV * (CD * M ^ 2 * ℓ)) * ((2 * ℓ) * (2 * ℓ) ^ 3) :=
        mul_le_mul a1 a2 (by positivity) (by positivity)
    _ = 16 * CV * CD * M ^ 2 * ℓ ^ 5 := by ring
    _ ≤ n / 128 - 1 := hK

theorem cOne_le : cOne ≤ 1 / 128 := by
  unfold cOne
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.add_one_le_exp (1 / 2 : ℝ)
  have h3 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have h4 : 4 ≤ Real.exp (3 / 2) := by rw [h3]; nlinarith
  rw [Real.exp_neg, inv_eq_one_div]
  have : 1 / Real.exp (3 / 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
  linarith

theorem norm_Z_le {S : Standing Λs n} (k : ℤ) : ‖S.Z k‖ ≤ 1 := by
  by_cases hk : 0 ≤ k ∧ k ≤ n
  · rcases signWord_eq_one_or S.F hk.1 hk.2 with h | h <;> simp [Standing.Z, h]
  · have : signWord S.F k = 0 := by
      unfold signWord
      rw [dite_eq_right (by omega)]
    simp [Standing.Z, this]

theorem Standing.F_eq_of_Z_eq (S : Standing Λs n) (i j : Fin (n + 1))
    (h : S.Z (i : ℕ) = S.Z (j : ℕ)) : S.F i = S.F j := by
  have hi : (0 : ℤ) ≤ ((i : ℕ) : ℤ) ∧ ((i : ℕ) : ℤ).toNat ≤ n := ⟨by positivity, by omega⟩
  have hj : (0 : ℤ) ≤ ((j : ℕ) : ℤ) ∧ ((j : ℕ) : ℤ).toNat ≤ n := ⟨by positivity, by omega⟩
  have hi' : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hj' : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  simp only [Standing.Z, signWord, hi, hj, Int.toNat_natCast, Fin.eta] at h
  cases hFi : S.F i <;> cases hFj : S.F j <;> simp [hFi, hFj, boolValue, hi', hj'] at h ⊢ <;>
    norm_num at h

theorem Nall_mono (P : ℂ[X]) {a b : ℝ} (hab : a ≤ b) : Nall P a ≤ Nall P b := by
  unfold Nall
  exact card_filter_mono fun x _ hx ↦ lt_of_lt_of_le hx hab

/-- The auxiliary working block of Section 10.2: `u'` is the largest integer `≤ n/128` with
`u' ≡ n (mod 2)`. -/
theorem exists_auxiliary_block {S : Standing Λs n} {C : CentralData S} (W : WorkingBlock C)
    (hu : (n : ℝ) / 128 < W.u) (hn : 768 ≤ n) (hU : uZero Λs n ≤ (n : ℝ) / 256) :
    ∃ W' : WorkingBlock C, (W'.u : ℝ) ≤ n / 128 ∧ (n : ℝ) / 128 - 2 ≤ W'.u := by
  have hun : n / 128 < W.u := by
    have h1 : ((n / 128 : ℕ) : ℝ) ≤ (n : ℝ) / 128 := Nat.cast_div_le
    exact_mod_cast h1.trans_lt hu
  have hWu : W.u = n - 2 * W.t := rfl
  have h2t := W.two_t_lt
  obtain ⟨t', ht'⟩ : ∃ t', t' = (n - n / 128 + 1) / 2 := ⟨_, rfl⟩
  have h128 : n ≤ 128 * (n / 128) + 127 := by omega
  have hlo : n / 128 ≤ n - 2 * t' + 1 := by omega
  have hhi : n - 2 * t' ≤ n / 128 := by omega
  have a : (n : ℝ) ≤ 128 * ((n / 128 : ℕ) : ℝ) + 127 := by exact_mod_cast h128
  have b : ((n / 128 : ℕ) : ℝ) ≤ ((n - 2 * t' : ℕ) : ℝ) + 1 := by exact_mod_cast hlo
  have c : (768 : ℝ) ≤ n := by exact_mod_cast hn
  have hlong : uZero Λs n ≤ ((n - 2 * t' : ℕ) : ℝ) - 1 := by linarith
  refine ⟨⟨t', by omega, fun k hk1 hk2 ↦ W.agree k (by omega) (by omega), hlong⟩, ?_, ?_⟩
  · change ((n - 2 * t' : ℕ) : ℝ) ≤ n / 128
    have : ((n - 2 * t' : ℕ) : ℝ) ≤ ((n / 128 : ℕ) : ℝ) := by exact_mod_cast hhi
    exact this.trans Nat.cast_div_le
  · change (n : ℝ) / 128 - 2 ≤ ((n - 2 * t' : ℕ) : ℝ)
    linarith

/-- Section 10.2 (long agreement): for large `Λ`, a working block with `u > n/128` that carries
a defect or has full agreement is impossible. The recurrence is cyclotomic
(`cor:long-agreement-cyclotomic`), the root count on the auxiliary block with `u' ≤ n/128` empties
the arc of angle `1/384`, so `y` has period `Q₀ ∣ lcm(1, …, 4825)`; full agreement then forces
`Z` to be constant, and a defect is detected by the elementary endpoint test applied to the
period difference `Z_{i+Q₀} - Z_i`. -/
theorem long_agreement_impossible__sol :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C), (n : ℝ) / 128 < W.u →
      (W.HasDefect ∨ ∀ k : ℕ, k ≤ n → C.yc k = S.Z k) → False := by
  obtain ⟨CN, hCN, hRN⟩ := roots_near_minus_one
  obtain ⟨CL, hCL, hRC⟩ := root_count
  obtain ⟨CV, hCV, hcyc⟩ := long_agreement_cyclotomic
  obtain ⟨Q₀, hQ₀, hQ₀dvd⟩ := exists_period_constant
  obtain ⟨U₀, hU₀, hET⟩ := endpoint_test_nonzero
  have hCD : 0 < CDeg := by unfold CDeg; have := centralDegreeConstant_pos; positivity
  have hCH := CHank_pos
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 256 * (16 * CV * CDeg + 393216 * 23 * CL * CN +
      4 * 393216 * CHank + 2 * Q₀ * CDeg) + 6 * CDeg + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hKdef]; positivity
  have hKb : 6 * CDeg ≤ K ∧ 16 * CV * CDeg * 256 ≤ K ∧ 393216 * 23 * CL * CN ≤ K ∧
      4 * 393216 * CHank ≤ K - 1 ∧ 2 * Q₀ * CDeg * 256 ≤ K := by
    have h1 : 0 ≤ 16 * CV * CDeg := by positivity
    have h2 : 0 ≤ 393216 * 23 * CL * CN := by positivity
    have h3 : 0 ≤ 4 * 393216 * CHank := by positivity
    have h4 : 0 ≤ 2 * (Q₀ : ℝ) * CDeg := by positivity
    rw [hKdef]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hKb1, hKb2, hKb3, hKb4, hKb5⟩ := hKb
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = Q₀ + 7074 := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, N₀ = 16512 * Q₀ + 129 * ⌈U₀⌉₊ + 256 * Q₀ + 1024 := ⟨_, rfl⟩
  filter_upwards [hRN, hRC, defect_angle_range, eventually_ge_atTop (max 1 (CN + 1))]
    with Λs hRN hRC hdar hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛCN : CN + 1 ≤ Λs := le_trans (le_max_right _ _) hΛ
  have hT0 : (0 : ℝ) < 48 * Λs * (T : ℝ) ^ 3 := by
    have : (0 : ℝ) < T := by rw [hTdef]; positivity
    have : (0 : ℝ) < Λs := by linarith
    positivity
  filter_upwards [hRN, hRC, hdar, eventually_scale_comparison hΛ1,
    eventually_mul_ellOf_pow_le (pow_pos hK0 3),
    eventually_mul_ellOf_pow_le hT0,
    eventually_ge_atTop N₀] with n hRN hRC hdar hsc hell1 hell2 hnN₀
  intro S C W hu hcase
  obtain ⟨hM2n, hM3R, hn4, hΛlo, hΛhi, hr⟩ := hsc
  generalize hMdef : scaleM Λs n = M at hM2n hM3R hn4 hr hRN hRC
  generalize hℓdef : ellOf n = ℓ at hell1 hell2 hr hRN hRC
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2n
  have hℓ1 : 1 < ℓ := hℓdef ▸ ellOf_gt_one n
  have hR : scaleR Λs n = scaleLam Λs n * ℓ := by
    rw [← hℓdef, show scaleLam Λs n = scaleR Λs n / ellOf n from rfl,
      div_mul_cancel₀ _ (by linarith [ellOf_gt_one n] : ellOf n ≠ 0)]
  have hΛ0 : 1 ≤ scaleLam Λs n := hΛ1.trans hΛlo
  have hR1 : 1 ≤ scaleR Λs n := by rw [hR]; exact one_le_mul_of_one_le_of_one_le hΛ0 hℓ1.le
  have hM3 : (M : ℝ) ^ 3 ≤ n := le_trans (le_mul_of_one_le_right (by positivity) hR1) hM3R
  have hKM : K * (M : ℝ) ^ 2 * ℓ ^ 5 ≤ n := mul_sq_mul_pow_five_le (by positivity) hM3 hell1
  have hTM : (T : ℝ) ≤ M := le_of_scale_lower (by linarith) (by positivity) (by positivity)
    hℓ1.le hΛhi (by rw [← hR]; exact hn4) hell2
  have hnN₀r : (16512 * Q₀ + 129 * U₀ + 256 * Q₀ + 1024 : ℝ) ≤ n := by
    have h1 : (N₀ : ℝ) ≤ n := by exact_mod_cast hnN₀
    have h2 : U₀ ≤ (⌈U₀⌉₊ : ℝ) := Nat.le_ceil _
    rw [hN₀] at h1; push_cast at h1; linarith
  have hn768 : 768 ≤ n := by omega
  have hQn : Q₀ ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by linarith
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hMl : (M : ℝ) * ℓ ≤ M ^ 2 * ℓ ^ 5 :=
    mul_le_mul (le_self_pow₀ hM1 (by norm_num)) (le_self_pow₀ hℓ1.le (by norm_num))
      (by linarith) (by positivity)
  have hM2l2 : (M : ℝ) ^ 2 * ℓ ^ 2 ≤ M ^ 2 * ℓ ^ 5 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hℓ1.le (by norm_num)) (by positivity)
  have hl5 : ℓ ≤ M ^ 2 * ℓ ^ 5 := (le_mul_of_one_le_left (by linarith) hM1).trans hMl
  have hX0 : (0 : ℝ) < M ^ 2 * ℓ ^ 5 := by positivity
  -- the signs on `I`
  have hWu : W.u = n - 2 * W.t := rfl
  have h2t := W.two_t_lt
  have hsign : ∀ i : ℕ, i < W.u - 1 →
      C.y ((W.t : ℤ) + 1 + i) = 1 ∨ C.y ((W.t : ℤ) + 1 + i) = -1 := by
    intro i hi
    have h := W.agree ((W.t : ℤ) + 1 + i) (by omega) (by omega)
    have hs := signWord_eq_one_or S.F (k := (W.t : ℤ) + 1 + i) (by omega) (by omega)
    simp only [CentralData.yc, Standing.Z] at h
    rcases hs with h' | h' <;> rw [h'] at h <;> push_cast at h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  -- the recurrence is cyclotomic
  have hWu1 : (n : ℝ) / 128 - 1 ≤ ((W.u - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ W.u := by
      have : (0 : ℝ) < W.u := lt_of_le_of_lt (by positivity) hu
      exact_mod_cast this
    rw [Nat.cast_sub h1, Nat.cast_one]; linarith
  have hdeg := C.degree_le
  rw [hMdef, hℓdef] at hdeg
  have hthr : CV * (C.P.natDegree : ℝ) * Real.log (2 * C.P.natDegree) *
      Real.log (6 * C.P.natDegree) ^ 3 ≤ ((W.u - 1 : ℕ) : ℝ) := by
    have hℓe : Real.log ((n : ℝ) + 3) = ℓ := hℓdef
    have hdeg' : (C.P.natDegree : ℝ) ≤ CDeg * (M : ℝ) ^ 2 * Real.log ((n : ℝ) + 3) := by
      rw [hℓe]; exact hdeg
    refine le_trans (cyc_threshold hCV hCD (by exact_mod_cast C.degree_pos) hdeg' hM1 hM3 ?_ ?_)
      hWu1
    · rw [hℓe]
      calc 6 * CDeg * ℓ ≤ K * ℓ := mul_le_mul_of_nonneg_right hKb1 (by linarith)
        _ ≤ K * (M ^ 2 * ℓ ^ 5) := mul_le_mul_of_nonneg_left hl5 hK0.le
        _ ≤ n := by linarith
    · rw [hℓe]
      have := mul_le_mul_of_nonneg_right hKb2 hX0.le
      have h768 : (768 : ℝ) ≤ n := by exact_mod_cast hn768
      linarith
  obtain ⟨Qz, hQP, hQcyc, hroots⟩ := hcyc C.y C.P C.minimal C.degree_pos ((W.t : ℤ) + 1)
    (W.u - 1) hthr hsign
  have hT : totalDrift C.Pc = 0 := by
    unfold totalDrift
    refine Multiset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨q, hq, hzq⟩ := hroots z hz
    have : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ q = 1 := by rw [← norm_pow, hzq, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne').mp h1
    simp [rootDrift, this]
  -- the auxiliary block and the empty arc
  have hUz : uZero Λs n ≤ (n : ℝ) / 256 := by
    have hMR0 : 0 ≤ (M : ℝ) ^ 2 * scaleR Λs n := by positivity
    have h1 := mul_le_mul_of_nonneg_right hM2 hMR0
    have e : (M : ℝ) * ((M : ℝ) ^ 2 * scaleR Λs n) = (M : ℝ) ^ 3 * scaleR Λs n := by ring
    have h2 := mul_le_mul_of_nonneg_right cOne_le hMR0
    rw [uZero, hMdef, mul_assoc]
    linarith
  obtain ⟨W', hW'1, hW'2⟩ := exists_auxiliary_block W hu hn768 hUz
  have hN' := hRN S C W' hW'1
  obtain ⟨hα', -⟩ := hdar S C W' hW'1
  have hα : (1 : ℝ) / 128 ≤ defectAngle n W'.t := by
    refine le_trans ?_ hα'
    rw [WorkingBlock.kappa, mul_div_assoc', le_div_iff₀ hn0]
    linarith
  have hNall : (Nall C.Pc (1 / 128) : ℝ) ≤ CN * M * ℓ :=
    le_trans (by exact_mod_cast Nall_mono C.Pc hα) hN'
  have hcount := hRC S C W' hW'1 (1 / 3072) (1 / 128)
    (one_div_le_one_div_of_le (by norm_num) (by rw [hTdef] at hTM; push_cast at hTM; linarith))
    (by norm_num) hα (by
      rw [hT, mul_zero, zero_div, add_zero, hr]
      have : CN < scaleLam Λs n := by linarith
      have hMl0 : (0 : ℝ) < M * ℓ := by positivity
      have := mul_lt_mul_of_pos_right this hMl0
      linarith) (by
      rw [hT, mul_zero, zero_div, add_zero, show (1 : ℝ) / 128 / (1 / 3072) = 24 by norm_num]
      have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num)
      have hlog0 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
      have hA : CL * (Nall C.Pc (1 / 128) : ℝ) * Real.log 24 ≤ CL * (CN * M * ℓ) * 23 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNall hCL.le) (by linarith) hlog0 (by positivity)
      have hB : (393216 * 23 * CL * CN) * ((M : ℝ) * ℓ) ≤ K * (M ^ 2 * ℓ ^ 5) :=
        mul_le_mul hKb3 hMl (by positivity) hK0.le
      linarith)
  rw [hT, mul_zero, zero_div, add_zero] at hcount
  have hlt : 4 * CHank * (M : ℝ) ^ 2 * ℓ ^ 2 / (n * (1 / 3072) * (1 / 128)) < 1 := by
    rw [div_lt_one (by positivity)]
    have h2 : (4 * 393216 * CHank) * ((M : ℝ) ^ 2 * ℓ ^ 2) ≤ (K - 1) * (M ^ 2 * ℓ ^ 5) :=
      mul_le_mul hKb4 hM2l2 (by positivity) (by linarith)
    linarith
  have hcard : Multiset.card (C.Pc.roots.filter
      (fun a ↦ rootAngle a ≤ 1 / 128 - 16 * (1 / 3072))) = 0 := by
    have : (Multiset.card (C.Pc.roots.filter
        (fun a ↦ rootAngle a ≤ 1 / 128 - 16 * (1 / 3072))) : ℝ) < 1 := by
      linarith
    exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
  have hempty : ∀ z ∈ (C.P.map (algebraMap ℚ ℂ)).roots, 1 / 384 < rootAngle z := by
    intro z hz
    have := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp hcard) z hz
    push Not at this
    norm_num at this ⊢
    linarith
  -- bounded period
  have hdvd := dvd_X_pow_sub_one_of_empty_arc hQ₀dvd hQP hQcyc hempty
  have hrec := C.minimal.2.1.of_dvd hdvd
  have hL : Q₀ * (2 * C.P.natDegree + 1) ≤ W.u - 1 := by
    have h2 : (2 * Q₀ * CDeg * 256) * ((M : ℝ) ^ 2 * ℓ ^ 5) ≤ K * (M ^ 2 * ℓ ^ 5) :=
      mul_le_mul_of_nonneg_right hKb5 hX0.le
    have h3 : (M : ℝ) ^ 2 * ℓ ≤ M ^ 2 * ℓ ^ 5 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hℓ1.le (by norm_num)) (by positivity)
    have h4 : (Q₀ : ℝ) * (2 * C.P.natDegree + 1) ≤ ((W.u - 1 : ℕ) : ℝ) := by
      have h5 : (Q₀ : ℝ) * C.P.natDegree ≤ Q₀ * (CDeg * M ^ 2 * ℓ) :=
        mul_le_mul_of_nonneg_left hdeg (by positivity)
      have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Q₀ * CDeg)
      linarith
    exact_mod_cast h4
  have hper := periodic_of_signs hQ₀ C.degree_pos hrec ((W.t : ℤ) + 1) (W.u - 1) hL hsign
  have hperc : ∀ k, C.yc (k + Q₀) = C.yc k := fun k ↦ by simp only [CentralData.yc, hper k]
  have hrM : (Q₀ + 7074 : ℝ) ≤ deficitScale Λs n := by
    rw [hr]
    rw [hTdef] at hTM; push_cast at hTM
    have : (M : ℝ) ≤ scaleLam Λs n * ℓ * M :=
      le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hΛ0 hℓ1.le)
    linarith
  have hQr : Q₀ + 7074 ≤ deficitScale Λs n := by exact_mod_cast hrM
  rcases hcase with hD | hfull
  · -- the defect case: the period difference and the elementary endpoint test
    have hkey : (Q₀ : ℝ) + n / 129 ≤ n / 128 := by linarith
    have hU0n : U₀ ≤ (n : ℝ) / 129 := by linarith
    have hQu : Q₀ < W.u := by
      have : (Q₀ : ℝ) < W.u := by linarith
      exact_mod_cast this
    obtain ⟨N, hN⟩ : ∃ N, N = n - Q₀ := ⟨_, rfl⟩
    have h2tN : 2 * W.t < N := by omega
    have hNt : N - 2 * W.t = W.u - Q₀ := by omega
    have hU : U₀ ≤ ((N - 2 * W.t : ℕ) : ℝ) := by
      rw [hNt, Nat.cast_sub hQu.le]; linarith
    have hNr : (N : ℝ) = n - Q₀ := by rw [hN, Nat.cast_sub hQn]
    have h2tr : (2 * W.t : ℝ) + W.u = n := by
      have : 2 * W.t + W.u = n := by omega
      exact_mod_cast this
    have ht : (W.t : ℝ) / (N - W.t) ≤ qZero := by
      have hpos : (0 : ℝ) < N - W.t := by rw [hNr]; linarith
      rw [qZero, div_le_div_iff₀ hpos (by norm_num), hNr]
      linarith
    have hZ2 : ∀ i ≤ N, ‖S.Z (i + Q₀) - S.Z i‖ ≤ 2 := fun i _ ↦ (norm_sub_le _ _).trans
      (by linarith [norm_Z_le (S := S) ((i : ℤ) + Q₀), norm_Z_le (S := S) (i : ℤ)])
    have hZ0 : ∀ i, W.t < i → i < N - W.t → S.Z (i + Q₀) - S.Z i = 0 := by
      intro i h1 h2
      rw [← W.agree (i + Q₀) (by omega) (by omega), ← W.agree i (by omega) (by omega), hperc,
        sub_self]
    have hZt : ‖S.Z (W.t + Q₀) - S.Z W.t‖ = 2 := by
      have hyt : C.yc W.t = S.Z (W.t + Q₀) := by
        rw [← hperc (W.t : ℤ)]; exact W.agree _ (by omega) (by omega)
      have hD' : C.yc W.t ≠ S.Z W.t := hD
      rw [hyt] at hD'
      rcases signWord_eq_one_or S.F (k := (W.t : ℤ) + Q₀) (by positivity) (by omega) with h1 | h1
        <;> rcases signWord_eq_one_or S.F (k := (W.t : ℤ)) (by positivity) (by omega) with h2 | h2
        <;> simp only [Standing.Z, h1, h2, ne_eq, not_true_eq_false] at hD' ⊢ <;> norm_num
    have hdegT : (endTestPoly W.t (N - 2 * W.t)).natDegree + Q₀ < deficitScale Λs n := by
      have := natDegree_endTestPoly W.t (N - 2 * W.t)
      rw [Lend_eq] at this
      omega
    have hne := hET N W.t (fun i ↦ S.Z (i + Q₀) - S.Z i) h2tN hU ht hZ2 hZ0 hZt
    have hmom := period_difference_moments (r := deficitScale Λs n) hQn (Z := S.Z)
      (fun f hf ↦ S.vanishing hf) (endTestPoly W.t (N - 2 * W.t)) hdegT
    rw [← hN] at hmom
    exact hne hmom
  · -- full agreement
    have hc := const_of_periodic_agreement (r := deficitScale Λs n) (by omega) hQ₀ (by omega)
      (by omega) hperc hfull (fun f hf ↦ S.vanishing hf)
    obtain ⟨i, j, hij⟩ := S.nonconstant
    apply hij
    apply S.F_eq_of_Z_eq
    rw [hc i (Nat.lt_succ_iff.mp i.isLt), hc j (Nat.lt_succ_iff.mp j.isLt)]

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.long_agreement_impossible__sol := @SymBoolFunc.long_agreement_impossible__sol

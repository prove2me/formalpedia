-- Prove2me | solution 1 for SymBoolFunc.FilterData.tests_vanish
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:56.990191+00:00
-- url     : https://prove2.me/submissions/330ca58e-f339-4e9c-afda-c146c4ad9cb1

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
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Theorems.hex_28.hex_4e.Thm_SymBoolFunc_natDegree_binTransform
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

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

open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

theorem polynomial_eq_of_eval_eq_off_one (P Q : K[X])
    (h : ∀ ν : K, ν ≠ 1 → P.eval ν = Q.eval ν) : P = Q := by
  apply P.eq_of_infinite_eval_eq Q
  apply (Set.finite_singleton (1 : K)).infinite_compl.mono
  intro ν hν
  exact h ν (by simpa using hν)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem natDegree_binTransform_le (n : ℕ) (f : ℂ[X]) : (binTransform n f).natDegree ≤ n := by
  unfold binTransform
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hl1 : (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)).natDegree ≤ 1 := by compute_degree
  have hl2 : (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)).natDegree ≤ 1 := by compute_degree
  calc _ ≤ (0 + k * 1) + (n - k) * 1 := by
        refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) ?_)
        · exact add_le_add (natDegree_C (R := ℂ) _).le
            ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ hl1))
        · exact (natDegree_pow_le).trans (Nat.mul_le_mul_left _ hl2)
    _ = n := by omega

/-- The binomial transform as a linear map. -/
noncomputable def binTransformLin (n : ℕ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun := binTransform n
  map_add' f g := by
    simp only [binTransform, eval_add, mul_add, C_add, add_mul, sum_add_distrib]
  map_smul' c f := by
    simp only [binTransform, RingHom.id_apply, mul_sum, smul_eq_C_mul]
    apply sum_congr rfl; intro k _
    rw [eval_mul, eval_C, show (n.choose k : ℂ) * (c * f.eval ((n : ℂ) - 2 * k)) =
      c * ((n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k)) by ring, C_mul]
    ring

theorem binTransform_sub (n : ℕ) (f g : ℂ[X]) :
    binTransform n (f - g) = binTransform n f - binTransform n g :=
  (binTransformLin n).map_sub f g

theorem binTransform_C {n : ℕ} (hn : 0 < n) (c : ℂ) : binTransform n (C c) = C c := by
  have h1 : C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X) + C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X) =
      1 := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← mul_add, show C (n : ℂ) - X + (C (n : ℂ) + X) = C (2 * n : ℂ) by
        rw [C_mul, C_ofNat]; ring,
      ← C_mul, show (1 / (2 * n : ℂ)) * (2 * n) = 1 by field_simp, C_1]
  have h := (add_pow (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X))
    (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)) n).symm
  rw [h1, one_pow] at h
  rw [binTransform]
  simp only [eval_C]
  calc _ = C c * ∑ k ∈ range (n + 1), (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)) ^ k *
        (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)) ^ (n - k) * (n.choose k : ℂ[X]) := by
        rw [mul_sum]; apply sum_congr rfl; intro k _; rw [C_mul, map_natCast]; ring
    _ = C c := by rw [h, mul_one]

theorem mem_degreeLT_succ_iff {n : ℕ} {f : ℂ[X]} :
    f ∈ degreeLT ℂ (n + 1) ↔ f.natDegree ≤ n := by
  rw [mem_degreeLT]
  by_cases hf : f = 0
  · simp [hf]
  · rw [degree_eq_natDegree hf]
    constructor
    · intro h; exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
    · intro h; exact_mod_cast Nat.lt_succ_of_le h

/-- Lemma `lem:binomial-transform`(a): the transform is a bijection of the polynomials of
degree at most `n`. -/
theorem binTransform_bijOn {n : ℕ} (hn : 0 < n) :
    Set.BijOn (binTransform n) {f | f.natDegree ≤ n} {f | f.natDegree ≤ n} := by
  have hinj : Set.InjOn (binTransform n) {f | f.natDegree ≤ n} := by
    intro f hf g hg hfg
    have h0 : binTransform n (f - g) = 0 := by rw [binTransform_sub, hfg, sub_self]
    have hd : (f - g).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hf hg)
    have h1 := natDegree_binTransform hn hd
    rw [h0, natDegree_zero] at h1
    have hc : f - g = C ((f - g).coeff 0) := eq_C_of_natDegree_eq_zero h1.symm
    rw [hc, binTransform_C hn, C_eq_zero] at h0
    rw [h0, C_0, sub_eq_zero] at hc
    exact hc
  refine ⟨fun f _ ↦ natDegree_binTransform_le n f, hinj, ?_⟩
  let L : degreeLT ℂ (n + 1) →ₗ[ℂ] degreeLT ℂ (n + 1) :=
    (binTransformLin n).restrict
      (fun f _ ↦ mem_degreeLT_succ_iff.2 (natDegree_binTransform_le n f))
  have : FiniteDimensional ℂ (degreeLT ℂ (n + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℂ (n + 1)).symm
  have hLinj : Function.Injective L := fun a b hab ↦ Subtype.ext
    (hinj (mem_degreeLT_succ_iff.1 a.2) (mem_degreeLT_succ_iff.1 b.2) (congrArg Subtype.val hab))
  have hLsurj := LinearMap.injective_iff_surjective.mp hLinj
  intro G hG
  obtain ⟨f, hf⟩ := hLsurj ⟨G, mem_degreeLT_succ_iff.2 hG⟩
  exact ⟨f.1, mem_degreeLT_succ_iff.1 f.2, congrArg Subtype.val hf⟩

/-- Lemma `lem:binomial-transform`(b): `S_f(z) = (1-z)^n (B f)(x(z))` for `z ≠ 1`. -/
theorem testGF_eval {n : ℕ} (hn : 0 < n) (f : ℂ[X]) {z : ℂ} (hz : z ≠ 1) :
    (testGF n f).eval z = (1 - z) ^ n * (binTransform n f).eval (xCoord n z) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h1 : 1 / (2 * n : ℂ) * (n - xCoord n z) = -z / (1 - z) := by
    unfold xCoord; field_simp; ring
  have h2 : 1 / (2 * n : ℂ) * (n + xCoord n z) = 1 / (1 - z) := by
    unfold xCoord; field_simp; ring
  simp only [testGF, binTransform, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    eval_add, h1, h2, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit : (1 - z) ^ n = (1 - z) ^ k * (1 - z) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hsplit, div_pow, div_pow, one_pow]
  field_simp
  rw [neg_pow]
  ring

/-- `M_{n,k}(G)(z) = ∑_{i ≤ k} G_i (n(1+z))^i (1-z)^{k-i}`, the polynomial `(1-z)^k G(x(z))`. -/
noncomputable def mobiusPoly (n k : ℕ) (G : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (k + 1), C (G.coeff i) * (C (n : ℂ) * (1 + X)) ^ i * (1 - X) ^ (k - i)

theorem mobiusPoly_eval (n : ℕ) {k : ℕ} {G : ℂ[X]} (hG : G.natDegree ≤ k) {z : ℂ}
    (hz : z ≠ 1) : (mobiusPoly n k G).eval z = (1 - z) ^ k * G.eval (xCoord n z) := by
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  rw [mobiusPoly, eval_finsetSum, G.eval_eq_sum_range' (Nat.lt_succ_of_le hG), mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, eval_sub, xCoord]
  rw [div_pow, show (1 - z) ^ k = (1 - z) ^ (k - i) * (1 - z) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hi']]
  field_simp

theorem testGF_eq_mobiusPoly {n : ℕ} (hn : 0 < n) (f : ℂ[X]) :
    testGF n f = mobiusPoly n n (binTransform n f) := by
  apply polynomial_eq_of_eval_eq_off_one
  intro z hz
  rw [testGF_eval hn f hz, mobiusPoly_eval n (natDegree_binTransform_le n f) hz]

theorem coeff_testGF (n : ℕ) (f : ℂ[X]) (k : ℕ) :
    (testGF n f).coeff k =
      if k ≤ n then (-1 : ℂ) ^ k * (n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k) else 0 := by
  rw [testGF, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

theorem xCoord_add_ne_zero {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    xCoord n z + n ≠ 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold xCoord
  rw [div_add' _ _ _ h2]
  refine div_ne_zero ?_ h2
  intro h
  apply hn'
  linear_combination h / 2

theorem lamCoord_xCoord {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    lamCoord n (xCoord n z) = z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h3 := xCoord_add_ne_zero hn hz
  unfold lamCoord
  rw [div_eq_iff h3]
  unfold xCoord
  field_simp
  ring

/-- Lemma `lem:binomial-transform`(d), equation `eq:moebius-factor`. -/
theorem moebius_factor {n : ℕ} (hn : 0 < n) {lam x : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hx : x ≠ -(n : ℂ)) :
    1 - lamCoord n x / lam = 2 * n / (x + n) * ((x - xCoord n lam) / (n - xCoord n lam)) ∧
      1 - lamCoord n x = 2 * n / (x + n) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1' : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hx' : x + n ≠ 0 := by intro h; apply hx; linear_combination h
  have hd : (n : ℂ) - xCoord n lam ≠ 0 := by
    unfold xCoord
    rw [sub_div' h1']
    refine div_ne_zero ?_ h1'
    intro h
    apply h0
    have : (n : ℂ) * (-2 * lam) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hn'
    · linear_combination -h / 2
  constructor
  · have e1 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ h0
    unfold lamCoord xCoord at *
    field_simp
    linear_combination (x - x * lam - n - n * lam) * e1
  · unfold lamCoord; field_simp; ring

/-- Lemma `lem:binomial-transform`(d), consequence: `D(z) = (1-z)^K D♯(x(z))` for `z ≠ 1`. -/
theorem filterPoly_eval_eq_sharpPoly {n : ℕ} (hn : 0 < n) {K : ℕ} {μ : Fin K → ℂ}
    (hμ : ∀ i, μ i ≠ 0 ∧ μ i ≠ 1) {z : ℂ} (hz : z ≠ 1) :
    (filterPoly μ).eval z = (1 - z) ^ K * (sharpPoly n μ).eval (xCoord n z) := by
  have hx : xCoord n z ≠ -(n : ℂ) := by
    intro h; apply xCoord_add_ne_zero hn hz; rw [h]; ring
  have h2 : 2 * (n : ℂ) / (xCoord n z + n) = 1 - z := by
    have := (moebius_factor hn (lam := 2) (by norm_num) (by norm_num) hx).2
    rw [← this, lamCoord_xCoord hn hz]
  simp only [filterPoly, sharpPoly, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h := (moebius_factor hn (hμ i).1 (hμ i).2 hx).1
  rw [lamCoord_xCoord hn hz, h2] at h
  rw [show 1 - (μ i)⁻¹ * z = 1 - z / μ i by ring, h]
  ring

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

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem map_twoSidedRecurrence_value {S : Type*} [CommRing S] (f : R →+* S)
    (y : ℤ → R) (P : R[X]) (k : ℤ) :
    f (P.sum (fun j a ↦ y (k + j) * a)) =
      (P.map f).sum (fun j a ↦ f (y (k + j)) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Polynomial.sum_fin (fun j a ↦ f (y (k + j)) * a) (fun _ ↦ mul_zero _)
      (degree_map_le.trans_lt hd)]
  simp only [map_sum, map_mul, coeff_map]

/-- Changing coefficient rings preserves a two-sided polynomial recurrence. -/
theorem TwoSidedPolynomialRecurrence.map {S : Type*} [CommRing S] {y : ℤ → R}
    {P : R[X]} (hy : TwoSidedPolynomialRecurrence y P) (f : R →+* S) :
    TwoSidedPolynomialRecurrence (fun k ↦ f (y k)) (P.map f) := by
  intro k
  rw [← map_twoSidedRecurrence_value, hy k, map_zero]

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

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem shift_eq_zero {w : ℤ → K} (h : sequenceShift w = 0) : w = 0 := by
  funext k
  have := congrFun h (k - 1)
  simpa [sequenceShift] using this

/-- The minimal polynomial of a two-sided sequence does not vanish at zero. -/
theorem IsMinimalPolynomial.coeff_zero_ne_zero {y : ℤ → K} {P : K[X]}
    (hP : IsMinimalPolynomial y P) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ : X ∣ P := X_dvd_iff.mpr h0
  have hQrec : TwoSidedPolynomialRecurrence y Q := by
    have hy := twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1
    rw [hQ, map_mul, Module.End.mul_apply, aeval_X] at hy
    exact twoSidedPolynomialRecurrence_iff_aeval.mpr (shift_eq_zero hy)
  have hdvd := hP.2.2 Q hQrec
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.1.ne_zero hQ
  have hle := natDegree_le_of_dvd hdvd hQ0
  rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hle
  omega

/-- A polynomial of degree below `d` annihilating `y` vanishes if some `d × d` Hankel matrix of
`y` is nonsingular. -/
theorem eq_zero_of_twoSidedHankel_det_ne_zero {y : ℤ → K} {R : K[X]} {k : ℤ} {d : ℕ}
    (hdet : (twoSidedHankel y k d).det ≠ 0) (hR : TwoSidedPolynomialRecurrence y R)
    (hRd : R.degree < d) : R = 0 := by
  classical
  let g : Fin d → K := fun j ↦ R.coeff j.val
  have hg : (twoSidedHankel y k d).mulVec g = 0 := by
    funext i
    have h := hR (k + i)
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + i + j) * a) (fun _ ↦ mul_zero _) hRd] at h
    simp only [Matrix.mulVec, dotProduct, twoSidedHankel, Matrix.of_apply, Pi.zero_apply, g]
    rw [← h]
  have hg0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hg
  ext j
  by_cases hj : j < d
  · have := congrFun hg0 ⟨j, hj⟩
    simpa [g] using this
  · rw [coeff_eq_zero_of_degree_lt (hRd.trans_le (by exact_mod_cast not_lt.mp hj)),
      coeff_zero]

/-- Minimality is preserved by an extension of the coefficient field. -/
theorem IsMinimalPolynomial.map {L : Type*} [Field L] (φ : K →+* L) {y : ℤ → K} {P : K[X]}
    (h : IsMinimalPolynomial y P) : IsMinimalPolynomial (fun k ↦ φ (y k)) (P.map φ) := by
  classical
  have hPm : (P.map φ).Monic := h.1.map φ
  refine ⟨hPm, h.2.1.map φ, ?_⟩
  intro Q hQ
  by_cases hd : P.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero h.1 hd, Polynomial.map_one]; exact one_dvd _
  have hdeg : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective φ.injective P
  have hRrec : TwoSidedPolynomialRecurrence (fun k ↦ φ (y k)) (Q %ₘ P.map φ) := by
    have hsplit := modByMonic_add_div Q (P.map φ)
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ ⊢
    have hP' := twoSidedPolynomialRecurrence_iff_aeval.mp (h.2.1.map φ)
    rw [← hsplit, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply] at hQ
    have hcomm : aeval sequenceShift (P.map φ) (aeval sequenceShift (Q /ₘ P.map φ)
        (fun k ↦ φ (y k))) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hP',
        map_zero]
    rw [hcomm, add_zero] at hQ
    exact hQ
  have hdet : (twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree).det ≠ 0 := by
    have h0 := twoSidedHankel_det_ne_zero h (Nat.one_le_iff_ne_zero.mpr hd) 0
    have hmap : twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree =
        (twoSidedHankel y 0 P.natDegree).map φ := by
      ext i j; simp [twoSidedHankel]
    have := RingHom.map_det φ (twoSidedHankel y 0 P.natDegree)
    rw [hmap, show (twoSidedHankel y 0 P.natDegree).map φ =
      φ.mapMatrix (twoSidedHankel y 0 P.natDegree) from rfl, ← this]
    exact (map_ne_zero φ).mpr h0
  have hR0 := eq_zero_of_twoSidedHankel_det_ne_zero hdet hRrec
    (by rw [← hdeg]; exact (degree_modByMonic_lt Q hPm).trans_le degree_le_natDegree)
  exact (modByMonic_eq_zero_iff_dvd hPm).mp hR0

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.minimal_complex (C : CentralData S) : IsMinimalPolynomial C.yc C.Pc := by
  have := C.minimal.map (algebraMap ℚ ℂ)
  have h1 : C.yc = fun k ↦ algebraMap ℚ ℂ (C.y k) := by
    funext k; simp [CentralData.yc]
  rw [h1]; exact this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem CentralData.Pc_eval_zero_ne (C : CentralData S) : C.Pc.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact C.minimal_complex.coeff_zero_ne_zero

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem rationalCoeff_mul_eq {T N D T' : ℂ[X]} (hD : D.coeff 0 ≠ 0) (h : T * N = D * T')
    (m : ℕ) : ∑ i ∈ range (m + 1), T.coeff i * rationalCoeff N D (m - i) = T'.coeff m := by
  have hD' : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have hps : (T : PowerSeries ℂ) * ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹) = T' := by
    rw [← mul_assoc, ← Polynomial.coe_mul, h, Polynomial.coe_mul, mul_comm (D : PowerSeries ℂ),
      mul_assoc, PowerSeries.mul_inv_cancel _ hD', mul_one]
  have := congrArg (PowerSeries.coeff m) hps
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simpa [rationalCoeff, Polynomial.coeff_coe] using this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem aeval_sequenceShift_eq_range (P : ℂ[X]) {K : ℕ} (hP : P.natDegree ≤ K) (y : ℤ → ℂ)
    (k : ℤ) : aeval sequenceShift P y k = ∑ i ∈ range (K + 1), P.coeff i * y (k + i) := by
  rw [aeval_sequenceShift_apply, sum_over_range' P (fun _ ↦ mul_zero _) (K + 1) (by omega)]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

theorem Standing.Z_eq_zero_of_gt {Λs : ℝ} {n : ℕ} (S : Standing Λs n) {k : ℤ} (hk : (n : ℤ) < k) :
    S.Z k = 0 := by
  unfold Standing.Z signWord
  rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; simp

theorem natDegree_testGF_le (n : ℕ) (f : ℂ[X]) : (testGF n f).natDegree ≤ n := by
  rw [testGF]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

theorem testPairing_eq_aeval (n : ℕ) (f : ℂ[X]) (a : ℤ → ℂ) :
    testPairing n f a = aeval sequenceShift (testGF n f) a 0 := by
  rw [aeval_sequenceShift_eq_range _ (natDegree_testGF_le n f), testPairing]
  apply sum_congr rfl; intro k hk
  have : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [coeff_testGF, this, ↓reduceIte, zero_add]

theorem natDegree_sharpPoly_le (n : ℕ) {K : ℕ} (μ : Fin K → ℂ) :
    (sharpPoly n μ).natDegree ≤ K := by
  rw [sharpPoly]
  refine (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ ↦
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le (xCoord n (μ i)))).trans ?_)
  simp

theorem sharp_coeff_ne_zero {n : ℕ} (hn : 0 < n) {μ : ℂ} (hμ : μ ≠ 0) :
    ((n : ℂ) - xCoord n μ)⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro h
  have hx : xCoord n μ = n := by linear_combination -h
  unfold xCoord at hx
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases h1 : (1 : ℂ) - μ = 0
  · rw [h1, div_zero] at hx; exact hn' hx.symm
  · rw [div_eq_iff h1] at hx
    have : (n : ℂ) * (2 * μ) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp this with h | h
    · exact hn' h
    · exact hμ (by linear_combination h / 2)

theorem sharpPoly_ne_zero {n : ℕ} (hn : 0 < n) {K : ℕ} {μ : Fin K → ℂ} (hμ : ∀ i, μ i ≠ 0) :
    sharpPoly n μ ≠ 0 := by
  rw [sharpPoly]
  exact prod_ne_zero_iff.mpr fun i _ ↦
    mul_ne_zero (C_ne_zero.mpr (sharp_coeff_ne_zero hn (hμ i))) (X_sub_C_ne_zero _)

theorem natDegree_sharpPoly {n : ℕ} (hn : 0 < n) {K : ℕ} {μ : Fin K → ℂ} (hμ : ∀ i, μ i ≠ 0) :
    (sharpPoly n μ).natDegree = K := by
  rw [sharpPoly, natDegree_prod _ _ fun i _ ↦
    mul_ne_zero (C_ne_zero.mpr (sharp_coeff_ne_zero hn (hμ i))) (X_sub_C_ne_zero _)]
  simp [natDegree_C_mul (sharp_coeff_ne_zero hn (hμ _))]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem lam_mem (i : Fin F.K) : F.lam i ∈ C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
  rw [← F.lam_spec]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)

theorem lam_ne_zero (i : Fin F.K) : F.lam i ≠ 0 := by
  intro h
  have := (Multiset.mem_filter.mp (F.lam_mem i)).1
  rw [h] at this
  exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp this)

theorem drift_lam (i : Fin F.K) : η < rootDrift (F.lam i) :=
  (Multiset.mem_filter.mp (F.lam_mem i)).2

include F in
theorem sigma_pos : 0 < W.sigma := by linarith [F.eta_pos, F.eta_le]

theorem tau_pos (i : Fin F.K) : 0 < F.tau i :=
  lt_of_lt_of_le F.sigma_pos ((le_max_right _ _).trans (F.tau_lower i))

theorem norm_mu_inv_lt (i : Fin F.K) : ‖(F.mu i)⁻¹‖ < 1 := by
  rw [FilterData.mu, norm_inv, norm_neg, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (F.tau_pos i))

theorem Df_eval_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : F.Df.eval z ≠ 0 := by
  rw [FilterData.Df, filterPoly, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h
  have h1 : (F.mu i)⁻¹ * z = 1 := by linear_combination -h
  have h2 : ‖(F.mu i)⁻¹ * z‖ < 1 := by
    rw [norm_mul]
    calc ‖(F.mu i)⁻¹‖ * ‖z‖ ≤ ‖(F.mu i)⁻¹‖ := mul_le_of_le_one_right (norm_nonneg _) hz
      _ < 1 := F.norm_mu_inv_lt i
  rw [h1, norm_one] at h2; exact lt_irrefl _ h2

theorem Df_coeff_zero : F.Df.coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]; exact F.Df_eval_ne_zero (by simp)

end FilterData

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mu_ne_zero (i : Fin F.K) : F.mu i ≠ 0 := by
  rw [FilterData.mu]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

/-- The truncated generating polynomial `∑_{j ≤ n} φ_j z^j`. -/
noncomputable def Gtrunc : ℂ[X] :=
  ∑ j ∈ range (n + 1), Polynomial.C (F.phi j) * Polynomial.X ^ j

theorem coeff_Gtrunc (j : ℕ) : F.Gtrunc.coeff j = if j < n + 1 then F.phi j else 0 := by
  rw [Gtrunc, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]; simp [mem_range]

theorem X_eq_aeval : F.X = aeval sequenceShift F.Gtrunc S.Z := by
  funext k
  rw [aeval_sequenceShift_eq_range F.Gtrunc (K := n) ?_, FilterData.X]
  · apply sum_congr rfl; intro j hj
    simp only [F.coeff_Gtrunc, mem_range.mp hj, ↓reduceIte]
  · rw [Gtrunc]
    refine (natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hj))

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mu_ne_one (i : Fin F.K) : F.mu i ≠ 1 := by
  intro h
  have h1 : ‖F.mu i‖ = 1 := by rw [h, norm_one]
  have h2 : ‖(F.mu i)⁻¹‖ < 1 := F.norm_mu_inv_lt i
  rw [norm_inv, h1, inv_one] at h2; exact lt_irrefl _ h2

theorem lam_ne_one (i : Fin F.K) : F.lam i ≠ 1 := by
  intro h
  have := F.drift_lam i
  rw [h, rootDrift, norm_one, Real.log_one, abs_zero] at this
  linarith [F.eta_pos]

/-- Lemma `lem:filter-properties`(b). -/
theorem tests_vanish__sol (f : ℂ[X]) (hf : f.degree < deficitScale Λs n)
    (hdvd : F.Dsharp ∣ binTransform n f) : testPairing n f F.X = 0 := by
  have hn : 0 < n := by have := W.two_t_lt; omega
  have hrn : deficitScale Λs n ≤ n := S.deficit_ge.trans (Nat.sub_le _ _)
  by_cases hf0 : f = 0
  · simp [testPairing, hf0]
  have hflt : f.natDegree < deficitScale Λs n := (natDegree_lt_iff_degree_lt hf0).mpr hf
  have hfn : f.natDegree ≤ n := by omega
  obtain ⟨Γ, hΓ⟩ := hdvd
  -- the test `f'` with transform `𝒞♯ Γ`
  have hDdeg : F.Dsharp.natDegree = F.K := natDegree_sharpPoly hn F.mu_ne_zero
  have hCdeg : F.Csharp.natDegree ≤ F.K := natDegree_sharpPoly_le n F.lam
  have hBdeg := natDegree_binTransform hn hfn
  have hCΓ : (F.Csharp * Γ).natDegree ≤ f.natDegree := by
    by_cases hΓ0 : Γ = 0
    · rw [hΓ0, mul_zero, natDegree_zero]; exact Nat.zero_le _
    · have hD0 : F.Dsharp ≠ 0 := sharpPoly_ne_zero hn F.mu_ne_zero
      rw [← hBdeg, hΓ, natDegree_mul hD0 hΓ0, hDdeg]
      exact natDegree_mul_le.trans (by omega)
  obtain ⟨f', hf'n, hf'⟩ := (binTransform_bijOn hn).surjOn (show F.Csharp * Γ ∈
    {g : ℂ[X] | g.natDegree ≤ n} from hCΓ.trans hfn)
  have hf'deg : f'.degree < deficitScale Λs n := by
    by_cases hf'0 : f' = 0
    · rw [hf'0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hf'0]
      have h1 : f'.natDegree = (F.Csharp * Γ).natDegree := by
        rw [← hf', natDegree_binTransform hn hf'n]
      exact_mod_cast (h1.trans_le hCΓ).trans_lt hflt
  -- the polynomial identity `S_f 𝒞 = 𝒟 S_{f'}`
  have hident : testGF n f * F.Cf = F.Df * testGF n f' := by
    apply polynomial_eq_of_eval_eq_off_one
    intro z hz
    have hlμ : ∀ i, F.mu i ≠ 0 ∧ F.mu i ≠ 1 := fun i ↦ ⟨F.mu_ne_zero i, F.mu_ne_one i⟩
    have hll : ∀ i, F.lam i ≠ 0 ∧ F.lam i ≠ 1 := fun i ↦ ⟨F.lam_ne_zero i, F.lam_ne_one i⟩
    rw [eval_mul, eval_mul, testGF_eq_mobiusPoly hn, testGF_eq_mobiusPoly hn,
      mobiusPoly_eval n (natDegree_binTransform_le n f) hz,
      mobiusPoly_eval n (natDegree_binTransform_le n f') hz, hΓ, hf',
      FilterData.Cf, FilterData.Df, filterPoly_eval_eq_sharpPoly hn hll hz,
      filterPoly_eval_eq_sharpPoly hn hlμ hz, eval_mul, eval_mul, FilterData.Csharp,
      FilterData.Dsharp]
    ring
  -- compare the pairings
  have hvan : testPairing n f' S.Z = 0 := S.vanishing hf'deg
  rw [testPairing_eq_aeval, F.X_eq_aeval, ← Module.End.mul_apply, ← map_mul, ← hvan,
    testPairing_eq_aeval, ← sub_eq_zero, ← Pi.sub_apply, ← LinearMap.sub_apply, ← map_sub,
    aeval_sequenceShift_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp only
  by_cases hj : j ≤ n
  · rw [coeff_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← rationalCoeff_mul_eq F.Df_coeff_zero hident j]
    have : ∑ x ∈ range (j + 1), (testGF n f).coeff x * F.Gtrunc.coeff (j - x) =
        ∑ i ∈ range (j + 1), (testGF n f).coeff i * rationalCoeff F.Cf F.Df (j - i) := by
      apply sum_congr rfl; intro i hi
      have : j - i < n + 1 := by omega
      simp only [F.coeff_Gtrunc, this, ↓reduceIte]; rfl
    rw [this, sub_self, mul_zero]
  · have : (n : ℤ) < 0 + j := by omega
    rw [S.Z_eq_zero_of_gt this, zero_mul]

end FilterData

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.FilterData.tests_vanish__sol := @SymBoolFunc.FilterData.tests_vanish__sol

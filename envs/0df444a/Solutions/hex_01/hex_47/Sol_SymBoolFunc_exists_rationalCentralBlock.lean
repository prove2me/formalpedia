-- Prove2me | solution 1 for SymBoolFunc.exists_rationalCentralBlock
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:47.935562+00:00
-- url     : https://prove2.me/submissions/2f17c689-233e-4b4c-879f-e149ed48eeff

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Theorems.hex_e5.hex_f7.Thm_SymBoolFunc_exists_trimmed_hankel_rank
import Theorems.hex_48.hex_81.Thm_SymBoolFunc_norm_centralPolynomial_arc_le

section

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

theorem dite_eq_left {α : Sort*} {p : Prop} [Decidable p] {x : p → α} {y : ¬p → α} (h : p) :
    dite p x y = x h := dif_pos h

namespace Finset

theorem prod_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod h0 h1

end Finset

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

open Polynomial Finset Filter Metric Set
open scoped Topology

theorem norm_complex_signProfile {n : ℕ} (F : Profile n) (k : Fin (n + 1)) :
    ‖(signProfile F k : ℂ)‖ = 1 := by
  cases hk : F k <;> norm_num [signProfile, hk]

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

open Finset

theorem sqrt_mul_smallArcRadius {n : ℕ} (hn : 0 < n) (r : ℕ) :
    Real.sqrt n * smallArcRadius n r = Real.exp (-(3 / 2 : ℝ)) * Real.sqrt r := by
  unfold smallArcRadius
  rw [Real.sqrt_div (Nat.cast_nonneg r)]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset MeasureTheory Set

theorem binomialWeight_eq (n k : ℕ) (p : ℝ) :
    binomialWeight n k p = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  simp [binomialWeight, bernsteinPolynomial]

theorem binomialWeight_nonneg (n k : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ binomialWeight n k p := by
  rw [binomialWeight_eq]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)

theorem continuous_binomialWeight (n k : ℕ) : Continuous (binomialWeight n k) :=
  (bernsteinPolynomial ℝ n k).continuous

/-- Polynomial cumulative binomial probability, including weight `k`. -/
noncomputable def binomialCdfPolynomial (n k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1), bernsteinPolynomial ℝ n j

noncomputable def binomialCdf (n k : ℕ) (p : ℝ) : ℝ :=
  (binomialCdfPolynomial n k).eval p

theorem binomialCdf_eq (n k : ℕ) (p : ℝ) :
    binomialCdf n k p = ∑ j ∈ Finset.range (k + 1), binomialWeight n j p := by
  simp [binomialCdf, binomialCdfPolynomial, binomialWeight, Polynomial.eval_finsetSum]

theorem derivative_binomialCdfPolynomial (n k : ℕ) :
    (binomialCdfPolynomial (n + 1) k).derivative =
      C (-(n + 1 : ℝ)) * bernsteinPolynomial ℝ n k := by
  induction k with
  | zero =>
    simp [binomialCdfPolynomial, bernsteinPolynomial.derivative_zero]
  | succ k ih =>
    have hsum : binomialCdfPolynomial (n + 1) (k + 1) =
        binomialCdfPolynomial (n + 1) k + bernsteinPolynomial ℝ (n + 1) (k + 1) := by
      simp only [binomialCdfPolynomial, Finset.sum_range_succ]
    rw [hsum, derivative_add, ih, bernsteinPolynomial.derivative_succ_aux]
    simp only [map_neg, map_add, map_natCast, map_one]
    ring

theorem binomialCdf_zero (n k : ℕ) : binomialCdf n k 0 = 1 := by
  simp [binomialCdf, binomialCdfPolynomial, Polynomial.eval_finsetSum,
    bernsteinPolynomial.eval_at_0]

theorem binomialCdf_one {n k : ℕ} (hk : k < n) : binomialCdf n k 1 = 0 := by
  rw [binomialCdf_eq]
  apply Finset.sum_eq_zero
  intro j hj
  rw [binomialWeight, bernsteinPolynomial.eval_at_1, ite_eq_right]
  have := Finset.mem_range.mp hj
  omega

/-- A polynomial proof of the beta–binomial antiderivative. -/
theorem integral_binomialWeight (n k : ℕ) (a b : ℝ) :
    (n + 1 : ℝ) * (∫ p in a..b, binomialWeight n k p) =
      binomialCdf (n + 1) k a - binomialCdf (n + 1) k b := by
  have hd (p : ℝ) : HasDerivAt (binomialCdf (n + 1) k)
      (-(n + 1 : ℝ) * binomialWeight n k p) p := by
    unfold binomialCdf binomialWeight
    simpa only [derivative_binomialCdfPolynomial, eval_mul, eval_C] using
      (binomialCdfPolynomial (n + 1) k).hasDerivAt p
  have hi : IntervalIntegrable (fun p ↦ -(n + 1 : ℝ) * binomialWeight n k p)
      volume a b := ((continuous_binomialWeight n k).const_mul _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ ↦ hd p) hi
  rw [intervalIntegral.integral_const_mul] at h
  linarith

theorem integral_binomialWeight_unit {n k : ℕ} (hk : k ≤ n) :
    (n + 1 : ℝ) * (∫ p in (0 : ℝ)..1, binomialWeight n k p) = 1 := by
  rw [integral_binomialWeight, binomialCdf_zero, binomialCdf_one (by omega), sub_zero]

theorem flatteningWeight_nonneg (n k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : 0 ≤ flatteningWeight n k a b := by
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg hab
  intro p hp
  exact binomialWeight_nonneg n k ⟨ha.trans hp.1, hp.2.trans hb⟩

theorem flatteningWeight_le_one {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : flatteningWeight n k a b ≤ 1 := by
  have hi : (∫ p in a..b, binomialWeight n k p) ≤
      ∫ p in (0 : ℝ)..1, binomialWeight n k p := by
    apply intervalIntegral.integral_mono_interval ha hab hb
    · apply (ae_restrict_iff' measurableSet_Ioc).mpr
      exact ae_of_all _ (fun p hp ↦ binomialWeight_nonneg n k ⟨hp.1.le, hp.2⟩)
    · exact (continuous_binomialWeight n k).intervalIntegrable _ _
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq
    (integral_binomialWeight_unit hk)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix

variable {K : Type*} [Field K]

omit [Field K] in
theorem hankel_submatrix_castSucc (x : ℕ → K) (k d : ℕ) :
    (hankel x k (d + 1)).submatrix Fin.castSucc Fin.castSucc = hankel x k d := rfl

end SymBoolFunc

end

section

namespace SymBoolFunc

variable {K : Type*} [Field K]

theorem hankelDet_shift (x : ℕ → K) (s k d : ℕ) :
    hankelDet (fun i ↦ x (s + i)) k d = hankelDet x (s + k) d := by
  unfold hankelDet
  congr 1
  ext i j
  simp only [hankel, Matrix.of_apply]
  congr 1
  omega

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- The monic recurrence with coefficient vector `c`, at position `k`. -/
def RecurrenceAt (x : ℕ → K) {d : ℕ} (c : Fin d → K) (k : ℕ) : Prop :=
  (∑ j : Fin d, x (k + j.val) * c j) = x (k + d)

/-- A finite recurrence on the half-open interval `[s,e)`. -/
def RecurrenceOn (x : ℕ → K) {d : ℕ} (c : Fin d → K) (s e : ℕ) : Prop :=
  ∀ k, s ≤ k → k + d < e → RecurrenceAt x c k

theorem singular_border_last_eq_zero {d : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (v : Fin (d + 1) → K)
    (hM : M.det = 0) (hB : (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0)
    (hv : ∀ i : Fin d, (M *ᵥ v) i.castSucc = 0) : (M *ᵥ v) (Fin.last d) = 0 := by
  have hmul : M.adjugate *ᵥ (M *ᵥ v) = 0 := by
    rw [mulVec_mulVec, Matrix.adjugate_mul, hM, zero_smul, zero_mulVec]
  have h := congrFun hmul (Fin.last d)
  change (∑ j, M.adjugate (Fin.last d) j * (M *ᵥ v) j) = 0 at h
  rw [Fin.sum_univ_castSucc] at h
  simp only [hv, mul_zero, Finset.sum_const_zero, zero_add] at h
  have hc : M.adjugate (Fin.last d) (Fin.last d) ≠ 0 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hB
  exact (mul_eq_zero.mp h).resolve_left hc

theorem hankel_mul_snoc (x : ℕ → K) (k d : ℕ) (c : Fin d → K) (i : Fin (d + 1)) :
    (hankel x k (d + 1) *ᵥ Fin.snoc c (-1)) i =
      (∑ j : Fin d, x (k + i.val + j.val) * c j) - x (k + i.val + d) := by
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [hankel, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
    Fin.val_last, mul_neg_one, sub_eq_add_neg]

/-- One zero next-size determinant extends the uniquely determined recurrence. -/
theorem recurrenceAt_extend (x : ℕ → K) {d k : ℕ} (c : Fin d → K)
    (hB : hankelDet x k d ≠ 0) (hM : hankelDet x k (d + 1) = 0)
    (hc : ∀ i : Fin d, RecurrenceAt x c (k + i.val)) : RecurrenceAt x c (k + d) := by
  have h := singular_border_last_eq_zero (hankel x k (d + 1)) (Fin.snoc c (-1)) hM
    (by rwa [hankel_submatrix_castSucc]) (fun i ↦ ?_)
  · rw [hankel_mul_snoc, Fin.val_last] at h
    exact sub_eq_zero.mp h
  · rw [hankel_mul_snoc, Fin.val_castSucc]
    exact sub_eq_zero.mpr (hc i)

theorem exists_initial_recurrence (x : ℕ → K) (s d : ℕ) (hB : hankelDet x s d ≠ 0) :
    ∃ c : Fin d → K, ∀ i : Fin d, RecurrenceAt x c (s + i.val) := by
  have hunit : IsUnit (hankel x s d) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hB)
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit (fun i ↦ x (s + i.val + d))
  refine ⟨c, fun i ↦ ?_⟩
  exact congrFun hc i

/-- Nonzero consecutive order-`d` minors and zero consecutive order-`d+1` minors
produce one recurrence on the entire finite block. -/
theorem exists_recurrenceOn_of_hankel (x : ℕ → K) {s e d : ℕ}
    (hL : s + 2 * d ≤ e + 1)
    (hB : ∀ k, s ≤ k → k + 2 * d ≤ e + 1 → hankelDet x k d ≠ 0)
    (hM : ∀ k, s ≤ k → k + 2 * (d + 1) ≤ e + 1 → hankelDet x k (d + 1) = 0) :
    ∃ c : Fin d → K, RecurrenceOn x c s e := by
  obtain ⟨c, hc⟩ := exists_initial_recurrence x s d (hB s le_rfl hL)
  refine ⟨c, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hsk hke
    by_cases hk : k < s + d
    · have he : s + (k - s) = k := by omega
      simpa only [he] using hc ⟨k - s, by omega⟩
    · have he : k - d + d = k := by omega
      have h := recurrenceAt_extend x c (k := k - d)
        (hB _ (by omega) (by omega)) (hM _ (by omega) (by omega)) (fun i ↦ ?_)
      · simpa only [he] using h
      · exact ih (k - d + i.val) (by omega) (by omega) (by omega)

/-- A nonsingular shifted Hankel block rules out a vanishing first recurrence coefficient. -/
theorem recurrence_first_coeff_ne_zero (x : ℕ → K) {s d : ℕ} (c : Fin (d + 1) → K)
    (hB : hankelDet x (s + 1) (d + 1) ≠ 0)
    (hc : ∀ i : Fin (d + 1), RecurrenceAt x c (s + i.val)) : c 0 ≠ 0 := by
  intro hc0
  let v : Fin (d + 1) → K := Fin.snoc (fun j : Fin d ↦ c j.succ) (-1)
  have hvec : hankel x (s + 1) (d + 1) *ᵥ v = 0 := by
    ext i
    have h := hc i
    unfold RecurrenceAt at h
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, hc0, mul_zero, zero_add, Fin.val_succ] at h
    rw [hankel_mul_snoc]
    change (∑ j : Fin d, x (s + 1 + i.val + j.val) * c j.succ) -
      x (s + 1 + i.val + d) = 0
    apply sub_eq_zero.mpr
    convert h using 1
    · apply Finset.sum_congr rfl
      intro j _
      congr 2
      omega
    · congr 1
      omega
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB))
  have hv : v = 0 := hinj (hvec.trans (Matrix.mulVec_zero _).symm)
  have h := congrFun hv (Fin.last d)
  exact one_ne_zero (by simpa only [v, Fin.snoc_last, Pi.zero_apply, neg_eq_zero] using h)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix

variable {K : Type*} [Field K]

theorem recurrenceValue_shift (x : ℕ → K) (P : K[X]) (s k : ℕ) :
    recurrenceValue (fun j ↦ x (s + j)) P k = recurrenceValue x P (s + k) := by
  simp only [recurrenceValue, Nat.add_assoc]

/-- Translation preserves the precise finite interval on which a recurrence holds. -/
theorem polynomialRecurrenceOn_shift (x : ℕ → K) (P : K[X]) (s L : ℕ) :
    PolynomialRecurrenceOn (fun j ↦ x (s + j)) P 0 L ↔
      PolynomialRecurrenceOn x P s (s + L) := by
  constructor
  · intro h k hsk hk
    have ht := h (k - s) (by omega) (by omega)
    rw [recurrenceValue_shift, Nat.add_sub_of_le hsk] at ht
    exact ht
  · intro h k _ hk
    rw [recurrenceValue_shift]
    exact h (s + k) (by omega) (by omega)

/-- The monic characteristic polynomial for the convention `x(k+d) = Σ x(k+j)c_j`. -/
noncomputable def recurrencePolynomial {d : ℕ} (c : Fin d → K) : K[X] :=
  X ^ d - ∑ j : Fin d, C (c j) * X ^ j.val

theorem degree_recurrencePolynomial {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).degree = d := by
  have h := degree_sum_fin_lt c
  unfold recurrencePolynomial
  rw [degree_sub_eq_left_of_degree_lt (by simpa only [degree_X_pow] using h), degree_X_pow]

theorem natDegree_recurrencePolynomial {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).natDegree = d :=
  natDegree_eq_of_degree_eq_some (degree_recurrencePolynomial c)

theorem monic_recurrencePolynomial {d : ℕ} (c : Fin d → K) : (recurrencePolynomial c).Monic :=
  (monic_X_pow d).sub_of_left (by simpa only [degree_X_pow] using degree_sum_fin_lt c)

theorem coeff_recurrencePolynomial_lt {d : ℕ} (c : Fin d → K) (j : Fin d) :
    (recurrencePolynomial c).coeff j.val = -c j := by
  classical
  simp [recurrencePolynomial, finsetSum_coeff, C_mul_X_pow_eq_monomial,
    coeff_monomial, Fin.val_inj, Nat.ne_of_lt j.isLt]

theorem coeff_recurrencePolynomial_top {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).coeff d = 1 := by
  have h : (recurrencePolynomial c).coeff (recurrencePolynomial c).natDegree = 1 := by
    rw [coeff_natDegree]
    exact (monic_recurrencePolynomial c).leadingCoeff
  simpa only [natDegree_recurrencePolynomial] using h

theorem recurrenceValue_eq_sum {d : ℕ} (x : ℕ → K) (P : K[X]) (k : ℕ)
    (hP : P.degree < d) : recurrenceValue x P k = ∑ j : Fin d, x (k + j.val) * P.coeff j.val :=
  (Polynomial.sum_fin (fun j a ↦ x (k + j) * a) (fun _ ↦ mul_zero _) hP).symm

theorem recurrenceValue_recurrencePolynomial {d : ℕ} (x : ℕ → K) (c : Fin d → K) (k : ℕ) :
    recurrenceValue x (recurrencePolynomial c) k =
      x (k + d) - ∑ j : Fin d, x (k + j.val) * c j := by
  have hdeg : (recurrencePolynomial c).degree < (d + 1 : ℕ) := by
    rw [degree_recurrencePolynomial]
    exact_mod_cast Nat.lt_succ_self d
  rw [recurrenceValue_eq_sum (d := d + 1) x _ k hdeg, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, coeff_recurrencePolynomial_lt,
    coeff_recurrencePolynomial_top, mul_neg, mul_one, Finset.sum_neg_distrib]
  ring

theorem polynomialRecurrenceOn_of_recurrenceOn {d s e : ℕ} (x : ℕ → K) (c : Fin d → K)
    (hc : RecurrenceOn x c s e) : PolynomialRecurrenceOn x (recurrencePolynomial c) s e := by
  intro k hsk hke
  rw [natDegree_recurrencePolynomial] at hke
  rw [recurrenceValue_recurrencePolynomial, hc k hsk hke, sub_self]

/-- A nonsingular order-`d` Hankel block rules out every nonzero lower-degree annihilator. -/
theorem degree_ge_of_polynomialRecurrenceOn (x : ℕ → K) {s e d : ℕ}
    (hL : s + 2 * d ≤ e + 1) (hB : hankelDet x s d ≠ 0)
    (P : K[X]) (hP : P ≠ 0) (hrec : PolynomialRecurrenceOn x P s e) : d ≤ P.natDegree := by
  by_contra hd
  have hd' : P.natDegree < d := lt_of_not_ge hd
  have hdeg : P.degree < d := (natDegree_lt_iff_degree_lt hP).mp hd'
  let v : Fin d → K := fun j ↦ P.coeff j.val
  have hvec : hankel x s d *ᵥ v = 0 := by
    ext i
    change (∑ j : Fin d, x (s + i.val + j.val) * P.coeff j.val) = 0
    rw [← recurrenceValue_eq_sum x P (s + i.val) hdeg]
    exact hrec _ (by omega) (by omega)
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB))
  have hv : v = 0 := hinj (hvec.trans (Matrix.mulVec_zero _).symm)
  have h := congrFun hv ⟨P.natDegree, hd'⟩
  exact (leadingCoeff_ne_zero.mpr hP) (by simpa only [v, Pi.zero_apply, coeff_natDegree] using h)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix InnerProductSpace Module
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Hadamard's inequality in the coordinates of an orthonormal basis. -/
theorem norm_orthonormalBasis_det_le [FiniteDimensional ℂ E] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ E) (v : Fin d → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have hdim : Module.finrank ℂ E = Fintype.card (Fin d) := Module.finrank_eq_card_basis b.toBasis
  let c := gramSchmidtOrthonormalBasis hdim v
  have hbc : ‖b.toBasis.det v‖ = ‖c.toBasis.det v‖ := by
    rw [b.toBasis.det.eq_smul_basis_det c.toBasis]
    simp only [AlternatingMap.smul_apply, smul_eq_mul, norm_mul,
      c.coe_toBasis, b.det_to_matrix_orthonormalBasis c, one_mul]
  rw [hbc, gramSchmidtOrthonormalBasis_det hdim v, norm_prod]
  apply Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
  intro i _
  have h := norm_inner_le_norm (𝕜 := ℂ) (c i) (v i)
  simpa only [c.orthonormal.1 i, one_mul] using h

/-- A cross-Gram matrix factors through the coordinates of any orthonormal basis. -/
theorem inner_matrix_eq_conjTranspose_mul {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ E)
    (x y : Fin d → E) :
    Matrix.of (fun i j ↦ ⟪x i, y j⟫_ℂ) =
      (b.toBasis.toMatrix x).conjTranspose * b.toBasis.toMatrix y := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Basis.toMatrix_apply,
    b.coe_toBasis_repr_apply, b.repr_apply_apply, RCLike.star_def, inner_conj_symm]
  exact (b.sum_inner_mul_inner (x i) (y j)).symm

/-- A determinant of inner products is bounded by the two products of vector norms. -/
theorem norm_inner_matrix_det_le_finite [FiniteDimensional ℂ E] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ E) (x y : Fin d → E) :
    ‖(Matrix.of (fun i j ↦ ⟪x i, y j⟫_ℂ)).det‖ ≤ (∏ i, ‖x i‖) * ∏ j, ‖y j‖ := by
  rw [inner_matrix_eq_conjTranspose_mul b x y, Matrix.det_mul, Matrix.det_conjTranspose,
    norm_mul, norm_star]
  exact mul_le_mul (norm_orthonormalBasis_det_le b x) (norm_orthonormalBasis_det_le b y)
    (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)

/-- The cross-Gram determinant estimate in an arbitrary complex inner-product space.
Only the finite span of the second family needs an orthogonal projection. -/
theorem norm_inner_matrix_det_le {d : ℕ} (x y : Fin d → E) :
    ‖(Matrix.of (fun i j ↦ ⟪x i, y j⟫_ℂ)).det‖ ≤ (∏ i, ‖x i‖) * ∏ j, ‖y j‖ := by
  classical
  by_cases hy : LinearIndependent ℂ y
  · let S := Submodule.span ℂ (Set.range y)
    let y' : Fin d → S := fun j ↦ ⟨y j, Submodule.subset_span (Set.mem_range_self j)⟩
    let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
    let : CompleteSpace S := FiniteDimensional.complete ℂ S
    have hdim : Module.finrank ℂ S = Fintype.card (Fin d) := finrank_span_eq_card hy
    let b := gramSchmidtOrthonormalBasis hdim y'
    let x' : Fin d → S := fun i ↦ S.orthogonalProjectionOnto (x i)
    have heq : Matrix.of (fun i j ↦ ⟪x i, y j⟫_ℂ) =
        Matrix.of (fun i j ↦ ⟪x' i, y' j⟫_ℂ) := by
      ext i j
      exact (S.inner_orthogonalProjectionOnto_eq_of_mem_right (y' j) (x i)).symm
    rw [heq]
    apply (norm_inner_matrix_det_le_finite b x' y').trans
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ ↦ norm_nonneg (y i))
    apply Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
    intro i _
    exact S.norm_orthogonalProjectionOnto_apply_le (x i)
  · have hdet : (Matrix.of (fun i j ↦ ⟪x i, y j⟫_ℂ)).det = 0 := by
      apply Matrix.det_eq_zero_of_not_linearIndependent_cols
      intro hcols
      let L : E →ₗ[ℂ] (Fin d → ℂ) := LinearMap.pi (fun i ↦ (innerSL ℂ (x i)).toLinearMap)
      apply hy
      apply LinearIndependent.of_comp L
      exact hcols
    rw [hdet, norm_zero]
    positivity

end SymBoolFunc

end

section

namespace SymBoolFunc

open MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem inner_toLp_eq_integral {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ t, conj (f t) * g t ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt
  rw [hft, hgt]
  simp [RCLike.inner_apply, mul_comm]

theorem norm_sq_toLp_eq_integral {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  have h : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = ∫ t, ((‖f t‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    calc
      _ = ⟪hf.toLp f, hf.toLp f⟫_ℂ := by
        simpa only [Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal] using
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)).symm
      _ = _ := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with t hft
        rw [hft]
        simpa only [Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal] using
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f t)
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- A pairing matrix whose second family has smaller pointwise norms obeys a Gram-type bound. -/
theorem norm_det_integral_le_of_norm_le {d : ℕ} (f g : Fin d → α → ℂ)
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hle : ∀ i, ∀ᵐ t ∂μ, ‖g i t‖ ≤ ‖f i t‖) :
    ‖(Matrix.of (fun i j ↦ ∫ t, conj (f i t) * g j t ∂μ)).det‖ ≤
      ∏ i, ∫ t, ‖f i t‖ ^ 2 ∂μ := by
  have hn (i : Fin d) : ‖(hg i).toLp (g i)‖ ≤ ‖(hf i).toLp (f i)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hf i).coeFn_toLp, (hg i).coeFn_toLp, hle i] with t hft hgt ht
    simpa only [hft, hgt] using ht
  have h := norm_inner_matrix_det_le (fun i ↦ (hf i).toLp (f i))
    (fun i ↦ (hg i).toLp (g i))
  simp_rw [inner_toLp_eq_integral] at h
  calc
    _ ≤ (∏ i, ‖(hf i).toLp (f i)‖) * ∏ i, ‖(hg i).toLp (g i)‖ := h
    _ ≤ (∏ i, ‖(hf i).toLp (f i)‖) * ∏ i, ‖(hf i).toLp (f i)‖ := by
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
      exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hn i)
    _ = ∏ i, ‖(hf i).toLp (f i)‖ ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      simp only [sq]
    _ = _ := by simp_rw [norm_sq_toLp_eq_integral]

/-- Splitting a complex weight between two square-integrable families gives the weighted
Gram bound. The weight itself need not be real or positive. -/
theorem norm_det_weighted_integral_le {d : ℕ} (f g : Fin d → α → ℂ) (A : α → ℂ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) (hA : AEStronglyMeasurable A μ)
    (he : ∀ i, Integrable (fun t ↦ ‖f i t‖ ^ 2 * ‖A t‖) μ)
    (hle : ∀ i, ∀ᵐ t ∂μ, ‖g i t‖ ≤ ‖f i t‖) :
    ‖(Matrix.of (fun i j ↦ ∫ t, conj (f i t) * g j t * A t ∂μ)).det‖ ≤
      ∏ i, ∫ t, ‖f i t‖ ^ 2 * ‖A t‖ ∂μ := by
  let w : α → ℂ := fun t ↦ (Real.sqrt ‖A t‖ : ℂ)
  let F : Fin d → α → ℂ := fun i t ↦ f i t * w t
  let G : Fin d → α → ℂ := fun i t ↦ g i t * (A t / w t)
  have hw : AEStronglyMeasurable w μ :=
    hA.aemeasurable.norm.sqrt.complex_ofReal.aestronglyMeasurable
  have hF (i : Fin d) : AEStronglyMeasurable (F i) μ := (hf i).mul hw
  have hG (i : Fin d) : AEStronglyMeasurable (G i) μ :=
    ((hg i).aemeasurable.mul (hA.aemeasurable.div hw.aemeasurable)).aestronglyMeasurable
  have hw_norm (t : α) : ‖w t‖ = Real.sqrt ‖A t‖ := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hdiv (t : α) : ‖A t / w t‖ = Real.sqrt ‖A t‖ := by
    rw [norm_div, hw_norm, Real.div_sqrt]
  have hFn (i : Fin d) (t : α) : ‖F i t‖ ^ 2 = ‖f i t‖ ^ 2 * ‖A t‖ := by
    dsimp only [F]
    rw [norm_mul, hw_norm, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  have hFm (i : Fin d) : MemLp (F i) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm (hF i)]
    simpa only [hFn] using he i
  have hGF (i : Fin d) : ∀ᵐ t ∂μ, ‖G i t‖ ≤ ‖F i t‖ := by
    filter_upwards [hle i] with t ht
    dsimp only [G, F]
    rw [norm_mul, norm_mul, hdiv, hw_norm]
    exact mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)
  have hGm (i : Fin d) : MemLp (G i) 2 μ := (hFm i).of_le (hG i) (hGF i)
  have hpair (i j : Fin d) (t : α) :
      conj (F i t) * G j t = conj (f i t) * g j t * A t := by
    by_cases ht : A t = 0
    · simp [F, G, w, ht]
    · have hw0 : w t ≠ 0 := by
        simpa only [w, ne_eq, Complex.ofReal_eq_zero, Real.sqrt_eq_zero',
          norm_le_zero_iff] using ht
      dsimp only [F, G]
      have hconj : conj (w t) = w t := by simp [w]
      rw [map_mul, hconj]
      field_simp
  have h := norm_det_integral_le_of_norm_le F G hFm hGm hGF
  simpa only [hpair, hFn] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open MeasureTheory Polynomial
open scoped ComplexConjugate

theorem unitCircleParam_pow (k : ℕ) (t : AddCircle (1 : ℝ)) :
    unitCircleParam t ^ k = fourier (k : ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, fourier_add]
    rfl

/-- Restriction of a polynomial to the unit circle. -/
noncomputable def circleEval (P : ℂ[X]) (t : AddCircle (1 : ℝ)) : ℂ :=
  P.eval (unitCircleParam t)

theorem continuous_circleEval (P : ℂ[X]) : Continuous (circleEval P) :=
  P.continuous.comp continuous_unitCircleParam

theorem integrable_circleEval (P : ℂ[X]) :
    Integrable (circleEval P) AddCircle.haarAddCircle :=
  (continuous_circleEval P).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem fourierCoeff_circleEval (P : ℂ[X]) (k : ℕ) :
    fourierCoeff (circleEval P) (k : ℤ) = P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have he : circleEval (P + Q) = circleEval P + circleEval Q := by
      funext t
      simp [circleEval]
    rw [he, fourierCoeff.add (integrable_circleEval P) (integrable_circleEval Q)]
    simpa only [Pi.add_apply, coeff_add] using congrArg₂ (· + ·) hP hQ
  | monomial n c =>
    have he : circleEval (monomial n c) = fun t ↦ c * fourier (n : ℤ) t := by
      funext t
      simp only [circleEval, eval_monomial, unitCircleParam_pow]
    rw [he, fourierCoeff.const_mul, fourierCoeff_fourier]
    by_cases hn : n = k
    · subst k
      simp
    · simp [coeff_monomial, hn, Ne.symm hn]

/-- Fourier coefficient extraction in exactly the normalization used for the determinant bound. -/
theorem coeff_eq_circle_integral (P : ℂ[X]) (k : ℕ) :
    P.coeff k = ∫ t, conj (unitCircleParam t ^ k) * circleEval P t
      ∂AddCircle.haarAddCircle := by
  rw [← fourierCoeff_circleEval P k]
  simp only [fourierCoeff, smul_eq_mul, fourier_neg, unitCircleParam_pow]

theorem shifted_pair_circle_integral (P : ℂ[X]) (b i j : ℕ) :
    (∫ t, conj (unitCircleParam t ^ i) *
      (conj (unitCircleParam t ^ j) * conj (unitCircleParam t ^ b)) * circleEval P t
      ∂AddCircle.haarAddCircle) = P.coeff (b + i + j) := by
  rw [coeff_eq_circle_integral]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [pow_add, map_mul]
  ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open MeasureTheory Polynomial Matrix
open scoped ComplexConjugate

/-- A consecutive Hankel matrix of polynomial coefficients. -/
noncomputable def coefficientHankel (A : ℂ[X]) (b d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of (fun i j ↦ A.coeff (b + i.val + j.val))

theorem circleEval_eq_sum {d : ℕ} (Q : ℂ[X]) (hQ : Q.natDegree < d)
    (t : AddCircle (1 : ℝ)) :
    circleEval Q t = ∑ k : Fin d, Q.coeff k.val * unitCircleParam t ^ k.val := by
  rw [circleEval, eval_eq_sum_range' hQ, ← Fin.sum_univ_eq_sum_range]

/-- The complex conjugates of the monic coefficient rows form a determinant-one matrix. -/
theorem det_conjugate_coefficient_matrix {d : ℕ} (Q : Fin d → ℂ[X])
    (hdeg : ∀ i, (Q i).natDegree = i.val) (hmonic : ∀ i, (Q i).Monic) :
    (Matrix.of (fun i j : Fin d ↦ conj ((Q i).coeff j.val))).det = 1 := by
  have he : Matrix.of (fun i j : Fin d ↦ conj ((Q i).coeff j.val)) =
      (Matrix.of (fun i j : Fin d ↦ (Q j).coeff i.val)).conjTranspose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [he, Matrix.det_conjTranspose, Matrix.det_matrixOfPolynomials Q hdeg hmonic, star_one]

theorem det_hankel_monic_change {d : ℕ} (A : ℂ[X]) (b : ℕ) (Q : Fin d → ℂ[X])
    (hdeg : ∀ i, (Q i).natDegree = i.val) (hmonic : ∀ i, (Q i).Monic) :
    (Matrix.of (fun i j ↦ ∑ k : Fin d, ∑ l : Fin d,
      conj ((Q i).coeff k.val) * A.coeff (b + k.val + l.val) *
        conj ((Q j).coeff l.val))).det = (coefficientHankel A b d).det := by
  let C : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of (fun i j ↦ conj ((Q i).coeff j.val))
  have hC : C.det = 1 := det_conjugate_coefficient_matrix Q hdeg hmonic
  have he : Matrix.of (fun i j ↦ ∑ k : Fin d, ∑ l : Fin d,
      conj ((Q i).coeff k.val) * A.coeff (b + k.val + l.val) *
        conj ((Q j).coeff l.val)) = C * coefficientHankel A b d * C.transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, C,
      coefficientHankel, Finset.sum_mul]
    exact Finset.sum_comm
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hC, one_mul, mul_one]

theorem circle_polynomial_pair_eq_sum {d : ℕ} (A P Q : ℂ[X]) (b : ℕ)
    (hP : P.natDegree < d) (hQ : Q.natDegree < d) :
    (∫ t, conj (circleEval P t) *
      (conj (circleEval Q t) * conj (unitCircleParam t ^ b)) * circleEval A t
      ∂AddCircle.haarAddCircle) =
      ∑ k : Fin d, ∑ l : Fin d, conj (P.coeff k.val) *
        A.coeff (b + k.val + l.val) * conj (Q.coeff l.val) := by
  let B (k l : Fin d) (t : AddCircle (1 : ℝ)) :=
    conj (unitCircleParam t ^ k.val) *
      (conj (unitCircleParam t ^ l.val) * conj (unitCircleParam t ^ b)) * circleEval A t
  have hB (k l : Fin d) : Continuous (B k l) := by
    exact ((Complex.continuous_conj.comp (continuous_unitCircleParam.pow k.val)).mul
      ((Complex.continuous_conj.comp (continuous_unitCircleParam.pow l.val)).mul
        (Complex.continuous_conj.comp (continuous_unitCircleParam.pow b)))).mul
      (continuous_circleEval A)
  have hi (k l : Fin d) : Integrable (fun t ↦ conj (P.coeff k.val) *
      B k l t * conj (Q.coeff l.val)) AddCircle.haarAddCircle :=
    ((continuous_const.mul (hB k l)).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (fun t ↦ conj (circleEval P t) *
      (conj (circleEval Q t) * conj (unitCircleParam t ^ b)) * circleEval A t) =
      (fun t ↦ ∑ k : Fin d, ∑ l : Fin d,
        conj (P.coeff k.val) * B k l t * conj (Q.coeff l.val)) := by
    funext t
    rw [circleEval_eq_sum P hP, circleEval_eq_sum Q hQ]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [B]
    ring
  rw [he, integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ (fun l _ ↦ hi k l))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ ↦ hi k l)]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_mul_const, integral_const_mul]
  congr 1
  congr 1
  exact shifted_pair_circle_integral A b k.val l.val

/-- The Gram bound for a consecutive coefficient determinant, for any monic tests of degrees
`0, …, d-1`. This is equation `eq:gram-determinant-bound` of the manuscript. -/
theorem norm_coefficientHankel_det_le {d : ℕ} (A : ℂ[X]) (b : ℕ) (Q : Fin d → ℂ[X])
    (hdeg : ∀ i, (Q i).natDegree = i.val) (hmonic : ∀ i, (Q i).Monic) :
    ‖(coefficientHankel A b d).det‖ ≤
      ∏ i, ∫ t, ‖circleEval (Q i) t‖ ^ 2 * ‖circleEval A t‖
        ∂AddCircle.haarAddCircle := by
  let f (i : Fin d) := circleEval (Q i)
  let g (i : Fin d) (t : AddCircle (1 : ℝ)) :=
    conj (circleEval (Q i) t) * conj (unitCircleParam t ^ b)
  have hf (i : Fin d) : Continuous (f i) := continuous_circleEval (Q i)
  have hg (i : Fin d) : Continuous (g i) :=
    (Complex.continuous_conj.comp (continuous_circleEval (Q i))).mul
      (Complex.continuous_conj.comp (continuous_unitCircleParam.pow b))
  have he (i : Fin d) : Integrable (fun t ↦ ‖f i t‖ ^ 2 * ‖circleEval A t‖)
      AddCircle.haarAddCircle :=
    (((hf i).norm.pow 2).mul (continuous_circleEval A).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle (i : Fin d) : ∀ᵐ t ∂AddCircle.haarAddCircle, ‖g i t‖ ≤ ‖f i t‖ := by
    filter_upwards [] with t
    simp [g, f, norm_pow]
  have h := norm_det_weighted_integral_le f g (circleEval A)
    (fun i ↦ (hf i).aestronglyMeasurable) (fun i ↦ (hg i).aestronglyMeasurable)
    (continuous_circleEval A).aestronglyMeasurable he hle
  have hm : Matrix.of (fun i j ↦ ∫ t, conj (f i t) * g j t * circleEval A t
      ∂AddCircle.haarAddCircle) = Matrix.of (fun i j ↦ ∑ k : Fin d, ∑ l : Fin d,
      conj ((Q i).coeff k.val) * A.coeff (b + k.val + l.val) *
        conj ((Q j).coeff l.val)) := by
    ext i j
    exact circle_polynomial_pair_eq_sum A (Q i) (Q j) b
      (by rw [hdeg]; exact i.isLt) (by rw [hdeg]; exact j.isLt)
  rw [hm, det_hankel_monic_change A b Q hdeg hmonic] at h
  exact h

/-- An integer-entry complex matrix has zero determinant whenever its determinant norm is
strictly smaller than one. Integrality is required only for the entries of this matrix. -/
theorem integer_matrix_det_eq_zero_of_norm_lt_one {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (hint : ∀ i j, ∃ z : ℤ, M i j = z) (hsmall : ‖M.det‖ < 1) : M.det = 0 := by
  classical
  choose Z hZ using hint
  have he : M = (Matrix.of Z).map (fun z : ℤ ↦ (z : ℂ)) := by
    ext i j
    exact hZ i j
  rw [he, ← Int.cast_det] at hsmall ⊢
  rw [Complex.norm_intCast] at hsmall
  have hlo : (-1 : ℤ) < (Matrix.of Z).det := by exact_mod_cast (abs_lt.mp hsmall).1
  have hhi : (Matrix.of Z).det < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hsmall).2
  have hz : (Matrix.of Z).det = 0 := by omega
  simp [hz]

theorem coefficientHankel_det_eq_zero_of_energy_bound {d : ℕ} (A : ℂ[X]) (b : ℕ)
    (Q : Fin d → ℂ[X]) (hdeg : ∀ i, (Q i).natDegree = i.val)
    (hmonic : ∀ i, (Q i).Monic) (B : Fin d → ℝ)
    (hint : ∀ i j : Fin d, ∃ z : ℤ, A.coeff (b + i.val + j.val) = z)
    (hB : ∀ i, (∫ t, ‖circleEval (Q i) t‖ ^ 2 * ‖circleEval A t‖
      ∂AddCircle.haarAddCircle) ≤ B i) (hprod : (∏ i, B i) < 1) :
    (coefficientHankel A b d).det = 0 := by
  apply integer_matrix_det_eq_zero_of_norm_lt_one _ hint
  apply lt_of_le_of_lt (norm_coefficientHankel_det_le A b Q hdeg hmonic)
  apply lt_of_le_of_lt _ hprod
  exact Finset.prod_le_prod₀
    (fun i _ ↦ integral_nonneg fun t ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _))
    (fun i _ ↦ hB i)

end SymBoolFunc

end

section

namespace SymBoolFunc

open MeasureTheory Polynomial

theorem sum_pred_range_twice (d : ℕ) :
    2 * (∑ j ∈ Finset.range (d + 1), ((j - 1 : ℕ) : ℝ)) = (d : ℝ) * ((d : ℝ) - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    nlinarith

theorem sum_pred_fin_twice {d : ℕ} (hd : 1 ≤ d) :
    2 * (∑ j : Fin d, ((j.val - 1 : ℕ) : ℝ)) = ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((j - 1 : ℕ) : ℝ)), sum_pred_range_twice]
  push_cast
  ring

theorem arc_energy_product {d : ℕ} (hd : 1 ≤ d) {W : ℝ} (hW : 0 < W) (ε : ℝ) :
    (∏ j : Fin d, 8 * W * Real.exp (-ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 4)) =
      Real.exp ((d : ℝ) * Real.log (8 * W) - ε ^ 2 * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 8) := by
  have h8W : 0 < 8 * W := by positivity
  conv_lhs => arg 2; ext j; rw [← Real.exp_log h8W, ← Real.exp_add]
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have hs : (∑ j : Fin d, ((j.val - 1 : ℕ) : ℝ)) =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 := by linarith [sum_pred_fin_twice hd]
  rw [hs]
  ring

theorem arc_energy_product_lt_one {d : ℕ} (hd : 1 ≤ d) {W ε : ℝ} (hW : 0 < W)
    (hlog : (d : ℝ) * Real.log (8 * W) <
      ε ^ 2 * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 8) :
    (∏ j : Fin d, 8 * W * Real.exp (-ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 4)) < 1 := by
  rw [arc_energy_product hd hW, Real.exp_lt_one_iff]
  linarith

/-- The small-arc contribution fits below the off-arc contribution under the first
numerical condition of the manuscript. -/
theorem arc_small_term_le {d : ℕ} {W η ε : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hη : η ≤ W * Real.exp (-(2 * ε + ε ^ 2 / 4) * d)) (j : Fin d) :
    4 * η * Real.exp (2 * j.val * ε) ≤
      4 * W * Real.exp (-ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 4) := by
  have hj : (j.val : ℝ) ≤ d := by exact_mod_cast j.isLt.le
  have hp : ((j.val - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.sub_le j.val 1).trans j.isLt.le
  have hexp : -(2 * ε + ε ^ 2 / 4) * d + 2 * j.val * ε ≤
      -ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 4 := by
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hj),
      mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hp)]
  calc
    _ ≤ 4 * (W * Real.exp (-(2 * ε + ε ^ 2 / 4) * d)) * Real.exp (2 * j.val * ε) := by
      gcongr
    _ = 4 * W * Real.exp (-(2 * ε + ε ^ 2 / 4) * d + 2 * j.val * ε) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

theorem norm_sq_mul_le_exp {u v : ℂ} {B x : ℝ} (hv : ‖v‖ ≤ B)
    (hu : ‖u‖ ≤ 2 * Real.exp x) : ‖u‖ ^ 2 * ‖v‖ ≤ 4 * B * Real.exp (2 * x) := by
  calc
    _ ≤ (2 * Real.exp x) ^ 2 * B :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2) hv (norm_nonneg _) (sq_nonneg _)
    _ = _ := by rw [two_mul x, Real.exp_add]; ring

/-- The energy estimate for any subset playing the role of the small arc. The hypotheses on
the test polynomial are precisely the two bounds to be supplied by the Chebyshev construction. -/
theorem circle_test_energy_le {d : ℕ} (A Q : ℂ[X]) (s : Set ℂ) {W η ε : ℝ}
    (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hη : η ≤ W * Real.exp (-(2 * ε + ε ^ 2 / 4) * d)) (j : Fin d)
    (hA : ∀ z, ‖z‖ = 1 → ‖A.eval z‖ ≤ W)
    (hAs : ∀ z, ‖z‖ = 1 → z ∈ s → ‖A.eval z‖ ≤ η)
    (hQ : ∀ z, ‖z‖ = 1 → ‖Q.eval z‖ ≤ 2 * Real.exp (j.val * ε))
    (hQs : ∀ z, ‖z‖ = 1 → z ∉ s →
      ‖Q.eval z‖ ≤ 2 * Real.exp (-ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 8)) :
    (∫ t, ‖circleEval Q t‖ ^ 2 * ‖circleEval A t‖ ∂AddCircle.haarAddCircle) ≤
      8 * W * Real.exp (-ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 4) := by
  have hpoint (t : AddCircle (1 : ℝ)) :
      ‖circleEval Q t‖ ^ 2 * ‖circleEval A t‖ ≤
        8 * W * Real.exp (-ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 4) := by
    have h4 : ‖circleEval Q t‖ ^ 2 * ‖circleEval A t‖ ≤
        4 * W * Real.exp (-ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 4) := by
      by_cases ht : unitCircleParam t ∈ s
      · have h := norm_sq_mul_le_exp (hAs _ (norm_unitCircleParam t) ht)
          (hQ _ (norm_unitCircleParam t))
        have he : 2 * ((j.val : ℝ) * ε) = 2 * j.val * ε := by ring
        rw [he] at h
        exact h.trans (arc_small_term_le hW hε hη j)
      · have h := norm_sq_mul_le_exp (hA _ (norm_unitCircleParam t))
          (hQs _ (norm_unitCircleParam t) ht)
        have he : 2 * (-ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 8) =
            -ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 4 := by ring
        rw [he] at h
        exact h
    have hp : 0 ≤ W * Real.exp (-ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 4) := by positivity
    nlinarith
  have h := integral_mono_of_nonneg
    (μ := AddCircle.haarAddCircle)
    (Filter.Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg ‖circleEval Q t‖)
      (norm_nonneg (circleEval A t)))
    (integrable_const (8 * W * Real.exp (-ε ^ 2 * ((j.val - 1 : ℕ) : ℝ) / 4)))
    (Filter.Eventually.of_forall hpoint)
  simpa using h

/-- Integer Hankel vanishing from the two numerical conditions and a family of monic
polynomials satisfying the arc-test bounds. This does not assert existence of that family. -/
theorem coefficientHankel_det_eq_zero_of_arc_tests {d : ℕ} (hd : 1 ≤ d)
    (A : ℂ[X]) (b : ℕ) (s : Set ℂ) {W η ε : ℝ} (hW : 0 < W) (hε : 0 ≤ ε)
    (hη : η ≤ W * Real.exp (-(2 * ε + ε ^ 2 / 4) * d))
    (hlog : (d : ℝ) * Real.log (8 * W) < ε ^ 2 * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 8)
    (hA : ∀ z, ‖z‖ = 1 → ‖A.eval z‖ ≤ W)
    (hAs : ∀ z, ‖z‖ = 1 → z ∈ s → ‖A.eval z‖ ≤ η)
    (hint : ∀ i j : Fin d, ∃ z : ℤ, A.coeff (b + i.val + j.val) = z)
    (Q : Fin d → ℂ[X]) (hdeg : ∀ i, (Q i).natDegree = i.val)
    (hmonic : ∀ i, (Q i).Monic)
    (hQ : ∀ i z, ‖z‖ = 1 → ‖(Q i).eval z‖ ≤ 2 * Real.exp (i.val * ε))
    (hQs : ∀ i z, ‖z‖ = 1 → z ∉ s →
      ‖(Q i).eval z‖ ≤ 2 * Real.exp (-ε ^ 2 * ((i.val - 1 : ℕ) : ℝ) / 8)) :
    (coefficientHankel A b d).det = 0 := by
  apply coefficientHankel_det_eq_zero_of_energy_bound A b Q hdeg hmonic
    (fun i ↦ 8 * W * Real.exp (-ε ^ 2 * ((i.val - 1 : ℕ) : ℝ) / 4)) hint
  · intro i
    exact circle_test_energy_le A (Q i) s hW.le hε hη i hA hAs (hQ i) (hQs i)
  · exact arc_energy_product_lt_one hd hW hlog

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

noncomputable def arcQuadratic (c : ℂ) : ℂ[X] := X ^ 2 + C (c - 1) * X + 1

theorem natDegree_arcQuadratic (c : ℂ) : (arcQuadratic c).natDegree = 2 := by
  unfold arcQuadratic
  compute_degree <;> norm_num

theorem monic_arcQuadratic (c : ℂ) : (arcQuadratic c).Monic := by
  rw [Monic, leadingCoeff, natDegree_arcQuadratic]
  norm_num [arcQuadratic, coeff_add, coeff_one, coeff_mul_X, coeff_C, coeff_X_pow]

/-- Homogenized and scaled Chebyshev polynomials of even degree. -/
noncomputable def arcEven (c : ℂ) : ℕ → ℂ[X]
  | 0 => 2
  | 1 => arcQuadratic c
  | m + 2 => arcQuadratic c * arcEven c (m + 1) -
      C (((1 + c) / 2) ^ 2) * X ^ 2 * arcEven c m

theorem arcEven_degree_monic (c : ℂ) (m : ℕ) :
    (arcEven c m).natDegree = 2 * m ∧ (m ≠ 0 → (arcEven c m).Monic) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [arcEven]
  | one => simp [arcEven, natDegree_arcQuadratic, monic_arcQuadratic]
  | more m ih₀ ih₁ =>
    have hm₁ : (arcEven c (m + 1)).Monic := ih₁.2 (by omega)
    have htop : (arcQuadratic c * arcEven c (m + 1)).natDegree = 2 * (m + 2) := by
      rw [(monic_arcQuadratic c).natDegree_mul hm₁, natDegree_arcQuadratic, ih₁.1]
      omega
    have htail : (C (((1 + c) / 2) ^ 2) * X ^ 2 * arcEven c m).natDegree ≤ 2 + 2 * m := by
      calc
        _ ≤ (C (((1 + c) / 2) ^ 2) * X ^ 2).natDegree + (arcEven c m).natDegree :=
          natDegree_mul_le
        _ ≤ 2 + 2 * m := by
          rw [ih₀.1]
          exact Nat.add_le_add_right (natDegree_C_mul_X_pow_le _ _) _
    have hlt : (C (((1 + c) / 2) ^ 2) * X ^ 2 * arcEven c m).natDegree <
        (arcQuadratic c * arcEven c (m + 1)).natDegree := by rw [htop]; omega
    constructor
    · rw [arcEven, natDegree_sub_eq_left_of_natDegree_lt hlt, htop]
    · intro _
      exact ((monic_arcQuadratic c).mul hm₁).sub_of_left (degree_lt_degree hlt)

theorem natDegree_arcEven (c : ℂ) (m : ℕ) : (arcEven c m).natDegree = 2 * m :=
  (arcEven_degree_monic c m).1

theorem monic_arcEven (c : ℂ) {m : ℕ} (hm : m ≠ 0) : (arcEven c m).Monic :=
  (arcEven_degree_monic c m).2 hm

/-- The recurrence is the scaled Chebyshev expression whenever its quadratic argument
satisfies the displayed algebraic relation. No nonzero hypotheses are needed in this form. -/
theorem eval_arcEven_of_relation (c z x : ℂ)
    (hx : (arcQuadratic c).eval z = (1 + c) * z * x) (m : ℕ) :
    (arcEven c m).eval z =
      2 * (((1 + c) / 2) * z) ^ m * (Chebyshev.T ℂ (m : ℤ)).eval x := by
  induction m using Nat.twoStepInduction with
  | zero => simp [arcEven]
  | one =>
    simp only [arcEven, Nat.cast_one, Chebyshev.T_one, eval_X, pow_one, hx]
    ring
  | more m ih₀ ih₁ =>
    simp only [arcEven, eval_sub, eval_mul, eval_C, eval_pow, eval_X, ih₀, ih₁,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Chebyshev.T_add_two,
      eval_sub, eval_mul, eval_ofNat, eval_X, hx, pow_succ]
    ring

/-- The Laurent-looking expression in the paper evaluates to an actual polynomial. -/
theorem eval_arcEven (c z : ℂ) (hc : 1 + c ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    (arcEven c m).eval z = 2 * (((1 + c) / 2) * z) ^ m *
      (Chebyshev.T ℂ (m : ℤ)).eval ((z + z⁻¹ - 1 + c) / (1 + c)) := by
  apply eval_arcEven_of_relation
  simp only [arcQuadratic, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  field_simp
  ring

/-- The monic tests, including the special degree-zero and degree-one cases. -/
noncomputable def arcTest (c : ℂ) (j : ℕ) : ℂ[X] :=
  if j < 2 then X ^ j else X ^ (j % 2) * arcEven c (j / 2)

theorem arcTest_degree_monic (c : ℂ) (j : ℕ) :
    (arcTest c j).natDegree = j ∧ (arcTest c j).Monic := by
  unfold arcTest
  split_ifs with hj
  · simp [monic_X_pow]
  · have hm : j / 2 ≠ 0 := by omega
    have hmonic := monic_arcEven c hm
    constructor
    · rw [(monic_X_pow _).natDegree_mul hmonic, natDegree_X_pow, natDegree_arcEven]
      omega
    · exact (monic_X_pow _).mul hmonic

theorem natDegree_arcTest (c : ℂ) (j : ℕ) : (arcTest c j).natDegree = j :=
  (arcTest_degree_monic c j).1

theorem monic_arcTest (c : ℂ) (j : ℕ) : (arcTest c j).Monic :=
  (arcTest_degree_monic c j).2

theorem eval_arcEven_unitCircle {c : ℝ} (hc : -1 < c) {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    (arcEven (c : ℂ) m).eval z = 2 * ((((1 + c) / 2 : ℝ) : ℂ) * z) ^ m *
      (((Chebyshev.T ℝ (m : ℤ)).eval ((2 * z.re - 1 + c) / (1 + c)) : ℝ) : ℂ) := by
  have hc' : 1 + (c : ℂ) ≠ 0 := by
    have : (1 + c : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hz' : z ≠ 0 := by intro h; simp [h] at hz
  rw [eval_arcEven (c : ℂ) z hc' hz', Complex.inv_eq_conj hz]
  have he : z + starRingEnd ℂ z = 2 * (z.re : ℂ) := by
    simpa only [RCLike.ofReal_eq_complex_ofReal, RCLike.re_eq_complex_re] using RCLike.add_conj z
  rw [he, Chebyshev.complex_ofReal_eval_T]
  push_cast
  rfl

/-- Off the exceptional arc the real Chebyshev argument belongs to `[-1,1]`. -/
theorem norm_arcEven_le_offArc {c : ℝ} (hc : -1 < c) {z : ℂ} (hz : ‖z‖ = 1)
    (hzc : -c ≤ z.re) (m : ℕ) :
    ‖(arcEven (c : ℂ) m).eval z‖ ≤ 2 * ((1 + c) / 2) ^ m := by
  have hcpos : 0 < 1 + c := by linarith
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq hz
  have hx : |(2 * z.re - 1 + c) / (1 + c)| ≤ 1 := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hcpos]; linarith
    · rw [div_le_iff₀ hcpos]; linarith
  rw [eval_arcEven_unitCircle hc hz]
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, hz, mul_one]
  rw [abs_of_pos (by positivity : 0 < (1 + c) / 2)]
  exact mul_le_of_le_one_right (by positivity) (Chebyshev.abs_eval_T_real_le_one _ hx)

/-- A real Chebyshev polynomial is bounded by an exponential on a hyperbolic interval. -/
theorem abs_chebyshev_le_exp {x t : ℝ} (ht : 0 ≤ t) (hx : |x| ≤ Real.cosh t) (m : ℕ) :
    |(Chebyshev.T ℝ (m : ℤ)).eval x| ≤ Real.exp (m * t) := by
  have hpos (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ Real.cosh t) :
      |(Chebyshev.T ℝ (m : ℤ)).eval y| ≤ Real.exp (m * t) := by
    by_cases hy1 : y ≤ 1
    · exact (Chebyshev.abs_eval_T_real_le_one _ (by rwa [abs_of_nonneg hy0])).trans
        (Real.one_le_exp_iff.mpr (by positivity))
    · have hy1' : 1 ≤ y := le_of_lt (lt_of_not_ge hy1)
      have ha0 := Real.arcosh_nonneg hy1'
      have hat : Real.arcosh y ≤ t := by
        have hco : Real.cosh (Real.arcosh y) ≤ Real.cosh t := by
          rwa [Real.cosh_arcosh hy1']
        have h := Real.cosh_le_cosh.mp hco
        simpa only [abs_of_nonneg ha0, abs_of_nonneg ht] using h
      conv_lhs => arg 1; rw [← Real.cosh_arcosh hy1', Chebyshev.T_real_cosh]
      have hm0 : 0 ≤ (m : ℝ) * Real.arcosh y := by positivity
      simp only [Int.cast_natCast, abs_of_pos (Real.cosh_pos _)]
      calc
        _ ≤ Real.exp (m * Real.arcosh y) := by
          rw [Real.cosh_eq]
          have he := Real.exp_le_exp.mpr (show -((m : ℝ) * Real.arcosh y) ≤
            (m : ℝ) * Real.arcosh y by linarith)
          linarith
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hat (Nat.cast_nonneg _))
  by_cases hx0 : 0 ≤ x
  · exact hpos x hx0 (by simpa only [abs_of_nonneg hx0] using hx)
  · have hxneg : x ≤ 0 := le_of_not_ge hx0
    have h := hpos (-x) (neg_nonneg.mpr hxneg) (by simpa only [abs_of_nonpos hxneg] using hx)
    simpa only [Chebyshev.T_eval_neg, abs_mul, abs_unit_intCast, one_mul] using h

theorem cos_half_lower {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 / 2 ≤ Real.cos ε := by
  have h := Real.one_sub_sq_div_two_le_cos (x := ε)
  nlinarith

/-- The global Chebyshev argument fits inside a hyperbolic interval of radius `2ε`.
This uses the elementary quadratic cosine bound and avoids inverse-trigonometric estimates. -/
theorem arc_argument_le_cosh {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    |(2 * z.re - 1 + Real.cos ε) / (1 + Real.cos ε)| ≤ Real.cosh (2 * ε) := by
  have hc := cos_half_lower hε0 hε1
  have hd : 0 < 1 + Real.cos ε := by linarith
  have hzre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq hz
  have hx : |(2 * z.re - 1 + Real.cos ε) / (1 + Real.cos ε)| ≤ 1 + ε ^ 2 := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hd]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := ε)
      have hp : 0 ≤ ε ^ 2 * Real.cos ε := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith [(abs_le.mp hzre).1]
    · rw [div_le_iff₀ hd]
      have hp : 0 ≤ ε ^ 2 * (1 + Real.cos ε) := by positivity
      nlinarith [(abs_le.mp hzre).2]
  apply hx.trans
  rw [Real.cosh_two_mul, Real.cosh_sq]
  have hs := Real.self_le_sinh_iff.mpr hε0
  nlinarith

theorem cos_le_exp_neg_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cos x ≤ Real.exp (-x ^ 2 / 2) := by
  have hc (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 < Real.cos y := by
    have h := cos_half_lower hy.1 hy.2
    linarith
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ Real.log (Real.cos t) + t ^ 2 / 2) (-Real.tan y + y) y := by
    convert ((Real.hasDerivAt_cos y).log (hc y hy).ne').add
      (((hasDerivAt_id y).pow 2).div_const 2) using 1 <;> try with_reducible_and_instances rfl
    · rfl
    · simp only [Real.tan_eq_sin_div_cos, id_eq]
      ring
  have hm : AntitoneOn (fun t ↦ Real.log (Real.cos t) + t ^ 2 / 2) (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd y (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := interior_subset hy
    have h := Real.le_tan hy'.1 (show y < Real.pi / 2 by linarith [Real.pi_gt_three, hy'.2])
    linarith
  have h := hm (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) ⟨hx0, hx1⟩ hx0
  simp only [Real.cos_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero] at h
  calc
    _ = Real.exp (Real.log (Real.cos x)) := (Real.exp_log (hc x ⟨hx0, hx1⟩)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem norm_arcEven_global {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖(arcEven (Real.cos ε : ℂ) m).eval z‖ ≤ 2 * Real.exp (2 * m * ε) := by
  have hc := cos_half_lower hε0 hε1
  have hc' : -1 < Real.cos ε := by linarith
  rw [eval_arcEven_unitCircle hc' hz]
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, hz, mul_one]
  rw [abs_of_pos (by linarith : 0 < (1 + Real.cos ε) / 2)]
  have hpow : ((1 + Real.cos ε) / 2) ^ m ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith [Real.cos_le_one ε])
  have hT := abs_chebyshev_le_exp (by positivity : 0 ≤ 2 * ε)
    (arc_argument_le_cosh hε0 hε1 hz) m
  have he : (m : ℝ) * (2 * ε) = 2 * m * ε := by ring
  rw [he] at hT
  calc
    _ ≤ 2 * 1 * Real.exp (2 * m * ε) := by gcongr
    _ = _ := by ring

theorem norm_arcEven_offArc_exp {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hzc : -Real.cos ε ≤ z.re) (m : ℕ) :
    ‖(arcEven (Real.cos ε : ℂ) m).eval z‖ ≤ 2 * Real.exp (-ε ^ 2 * m / 4) := by
  have hc := cos_half_lower hε0 hε1
  apply (norm_arcEven_le_offArc (by linarith : -1 < Real.cos ε) hz hzc m).trans
  have he : (1 + Real.cos ε) / 2 = Real.cos (ε / 2) ^ 2 := by
    rw [Real.cos_sq]
    rw [show 2 * (ε / 2) = ε by ring]
    ring
  rw [he]
  have hcos := cos_le_exp_neg_sq_div_two (by positivity : 0 ≤ ε / 2) (by linarith : ε / 2 ≤ 1)
  have hcos0 : 0 ≤ Real.cos (ε / 2) := by
    have h := cos_half_lower (by positivity : 0 ≤ ε / 2) (by linarith : ε / 2 ≤ 1)
    linarith
  calc
    _ ≤ 2 * (Real.exp (-(ε / 2) ^ 2 / 2) ^ 2) ^ m := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring

theorem norm_arcTest_global {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    ‖(arcTest (Real.cos ε : ℂ) j).eval z‖ ≤ 2 * Real.exp (j * ε) := by
  unfold arcTest
  split_ifs with hj
  · simp only [eval_pow, eval_X, norm_pow, hz, one_pow]
    have h := Real.one_le_exp_iff.mpr (show 0 ≤ (j : ℝ) * ε by positivity)
    linarith
  · simp only [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz, one_pow, one_mul]
    apply (norm_arcEven_global hε0 hε1 hz (j / 2)).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num : (0 : ℝ) ≤ 2)
    have h : 2 * ((j / 2 : ℕ) : ℝ) ≤ j := by
      exact_mod_cast (show 2 * (j / 2) ≤ j by omega)
    exact mul_le_mul_of_nonneg_right h hε0

theorem norm_arcTest_offArc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hzc : -Real.cos ε ≤ z.re) (j : ℕ) :
    ‖(arcTest (Real.cos ε : ℂ) j).eval z‖ ≤
      2 * Real.exp (-ε ^ 2 * ((j - 1 : ℕ) : ℝ) / 8) := by
  unfold arcTest
  split_ifs with hj
  · have hj' : j - 1 = 0 := by omega
    simp [eval_pow, hz, hj']
  · simp only [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz, one_pow, one_mul]
    apply (norm_arcEven_offArc_exp hε0 hε1 hz hzc (j / 2)).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num : (0 : ℝ) ≤ 2)
    have h : ((j - 1 : ℕ) : ℝ) ≤ 2 * ((j / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show j - 1 ≤ 2 * (j / 2) by omega)
    nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr h)]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Set

theorem half_le_tanh {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x / 2 ≤ Real.tanh x := by
  have hcosh : Real.cosh x ≤ 2 := by
    rw [Real.cosh_eq]
    have hp := (Real.exp_le_exp.mpr hx.2).trans Real.exp_one_lt_three.le
    have hm : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)
    linarith
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (le_div_iff₀ (Real.cosh_pos x)).mpr
  have hs := Real.self_le_sinh_iff.mpr hx.1
  nlinarith [mul_le_mul_of_nonneg_left hcosh hx.1]

theorem smallArcRadius_nonneg (n r : ℕ) : 0 ≤ smallArcRadius n r := by
  unfold smallArcRadius
  positivity

theorem smallArcRadius_le_one {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    smallArcRadius n r ≤ 1 := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : Real.exp (-(3 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hs : Real.sqrt ((r : ℝ) / n) ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    exact (div_le_one hnr).mpr (Nat.cast_le.mpr hr)
  unfold smallArcRadius
  simpa only [one_mul] using
    mul_le_mul he hs (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem smallArcRadius_sq {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (n : ℝ) * smallArcRadius n r ^ 2 = Real.exp (-(3 / 2 : ℝ)) ^ 2 * r := by
  unfold smallArcRadius
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem tiltWidth_mem {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    tiltWidth n r ∈ Icc (0 : ℝ) 1 := by
  have he := smallArcRadius_nonneg n r
  have he1 := smallArcRadius_le_one hn hr
  have h := half_le_tanh (x := smallArcRadius n r / 2) (by constructor <;> linarith)
  exact ⟨by unfold tiltWidth; linarith, (Real.tanh_lt_one _).le⟩

theorem quarter_radius_le_tiltWidth {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    smallArcRadius n r / 4 ≤ tiltWidth n r := by
  have he := smallArcRadius_nonneg n r
  have he1 := smallArcRadius_le_one hn hr
  have h := half_le_tanh (x := smallArcRadius n r / 2) (by constructor <;> linarith)
  dsimp [tiltWidth]
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset MeasureTheory Set

theorem coeff_coefficientPolynomial {K : Type*} [Semiring K] {n : ℕ}
    (H : Fin (n + 1) → K) (k : Fin (n + 1)) :
    (coefficientPolynomial H).coeff k.val = H k := by
  simp [coefficientPolynomial, finsetSum_coeff, coeff_monomial, Fin.val_inj]

theorem natDegree_coefficientPolynomial_le {K : Type*} [Semiring K] {n : ℕ}
    (H : Fin (n + 1) → K) : (coefficientPolynomial H).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_monomial_le (H k)).trans (Nat.le_of_lt_succ k.isLt)

theorem eval_coefficientPolynomial {K : Type*} [Semiring K] {n : ℕ}
    (H : Fin (n + 1) → K) (z : K) :
    (coefficientPolynomial H).eval z = ∑ k : Fin (n + 1), H k * z ^ k.val := by
  simp [coefficientPolynomial, eval_finsetSum, eval_monomial]

/-- A coefficient bound on the unit circle, also for a selected subset of the coefficients. -/
theorem norm_sum_pow_le {n : ℕ} (H : Fin (n + 1) → ℂ) (s : Finset (Fin (n + 1)))
    {C : ℝ} (hH : ∀ k ∈ s, ‖H k‖ ≤ C) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ k ∈ s, H k * z ^ k.val‖ ≤ s.card * C := by
  calc
    _ ≤ ∑ k ∈ s, ‖H k * z ^ k.val‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ s, C := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [norm_mul, norm_pow, hz, one_pow, mul_one] using hH k hk
    _ = _ := by simp

theorem norm_eval_coefficientPolynomial_le {n : ℕ} (H : Fin (n + 1) → ℂ)
    {C : ℝ} (hH : ∀ k, ‖H k‖ ≤ C) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(coefficientPolynomial H).eval z‖ ≤ (n + 1 : ℝ) * C := by
  rw [eval_coefficientPolynomial]
  simpa using norm_sum_pow_le H univ (fun k _ ↦ hH k) hz

theorem coeff_flattenedPolynomial {n : ℕ} (H : Fin (n + 1) → ℂ)
    (J : Finset (Fin (n + 1))) (a b : ℝ) {k : Fin (n + 1)} (hk : k ∈ J) :
    (flattenedPolynomial H J a b).coeff k.val = H k := by
  simp [flattenedPolynomial, coeff_coefficientPolynomial, hk]

theorem natDegree_flattenedPolynomial_le {n : ℕ} (H : Fin (n + 1) → ℂ)
    (J : Finset (Fin (n + 1))) (a b : ℝ) : (flattenedPolynomial H J a b).natDegree ≤ n :=
  natDegree_coefficientPolynomial_le _

theorem norm_flattenedPolynomial_le {n : ℕ} (H : Fin (n + 1) → ℂ)
    (hH : ∀ k, ‖H k‖ ≤ 1) (J : Finset (Fin (n + 1))) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(flattenedPolynomial H J a b).eval z‖ ≤ n + 1 := by
  unfold flattenedPolynomial
  simpa only [mul_one] using norm_eval_coefficientPolynomial_le
    (fun k ↦ if k ∈ J then H k else (flatteningWeight n k.val a b : ℂ) * H k)
    (C := 1) (fun k ↦ by
      split_ifs
      · exact hH k
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (flatteningWeight_nonneg n k.val ha hab hb)]
        simpa only [one_mul] using
          mul_le_mul (flatteningWeight_le_one (Nat.le_of_lt_succ k.isLt) ha hab hb)
            (hH k) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)) hz

theorem mem_centralWindow {n r : ℕ} {k : Fin (n + 1)} :
    k ∈ centralWindow n r ↔ |(k.val : ℝ) - n / 2| ≤ n * tiltWidth n r / 4 := by
  simp [centralWindow]

theorem coeff_centralPolynomial {n r : ℕ} (H : Fin (n + 1) → ℂ)
    {k : Fin (n + 1)} (hk : k ∈ centralWindow n r) :
    (centralPolynomial H r).coeff k.val = H k := coeff_flattenedPolynomial _ _ _ _ hk

theorem natDegree_centralPolynomial_le {n : ℕ} (H : Fin (n + 1) → ℂ) (r : ℕ) :
    (centralPolynomial H r).natDegree ≤ n := natDegree_flattenedPolynomial_le _ _ _ _

/-- The global estimate `eq:central-polynomial-global-bound` (with the stronger elementary constant
one). -/
theorem norm_centralPolynomial_le {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (H : Fin (n + 1) → ℂ) (hH : ∀ k, ‖H k‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(centralPolynomial H r).eval z‖ ≤ n + 1 := by
  have hτ := tiltWidth_mem hn hr
  apply norm_flattenedPolynomial_le H hH _ _ _ _ hz <;> linarith [hτ.1, hτ.2]

end SymBoolFunc

end

section

namespace SymBoolFunc

open MeasureTheory Polynomial

theorem exists_arcPoint_of_re_le {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : ‖z‖ = 1)
    (hre : z.re ≤ -Real.cos ε) : ∃ θ : ℝ, |θ| ≤ ε ∧ arcPoint θ = z := by
  have hnz : -z ≠ 0 := by
    intro h
    have := congrArg norm h
    simp [hz] at this
  have harg : |Complex.arg (-z)| ≤ ε := by
    by_contra h
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hε (Complex.abs_arg_le_pi (-z))
      (lt_of_not_ge h)
    rw [Real.cos_abs] at hlt
    have hco := Complex.cos_arg hnz
    simp only [Complex.neg_re, norm_neg, hz, div_one] at hco
    linarith
  refine ⟨Complex.arg (-z), harg, ?_⟩
  have he : Complex.exp ((Complex.arg (-z) : ℂ) * Complex.I) = -z := by
    simpa only [norm_neg, hz, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (-z)
  simp only [arcPoint, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I, he, neg_one_mul, neg_neg]

/-- Lemma `lem:small-arc-determinants` (Small arc and integer determinants). -/
theorem small_arc_integer_hankel_det_eq_zero {d : ℕ} (hd : 3 ≤ d)
    (A : ℂ[X]) (b : ℕ) {W η ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ W)
    (hAs : ∀ θ : ℝ, |θ| ≤ ε → ‖A.eval (arcPoint θ)‖ ≤ η)
    (hη : η ≤ W * Real.exp (-(2 * ε + ε ^ 2 / 4) * d))
    (hlog : (d : ℝ) * Real.log (8 * W) < ε ^ 2 * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 8)
    (hint : ∀ i j : Fin d, ∃ z : ℤ, A.coeff (b + i.val + j.val) = z) :
    (coefficientHankel A b d).det = 0 := by
  have hW : 0 ≤ W := (norm_nonneg _).trans (hA 1 (by simp))
  rcases hW.eq_or_lt with hW | hW
  · have hAz (z : ℂ) (hz : ‖z‖ = 1) : A.eval z = 0 :=
      norm_eq_zero.mp (le_antisymm (by simpa only [← hW] using hA z hz) (norm_nonneg _))
    have hAzero : A = 0 := by
      ext k
      rw [coeff_eq_circle_integral, coeff_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [] with t
      simp only [circleEval, hAz _ (norm_unitCircleParam t), mul_zero, Pi.zero_apply]
    rw [hAzero]
    let : NeZero d := ⟨by omega⟩
    have he : coefficientHankel (0 : ℂ[X]) b d = 0 := by ext i j; simp [coefficientHankel]
    rw [he, Matrix.det_zero]
  · let s : Set ℂ := {z | z.re ≤ -Real.cos ε}
    refine coefficientHankel_det_eq_zero_of_arc_tests (by omega) A b s hW hε0.le hη hlog
      hA ?_ hint (fun i : Fin d ↦ arcTest (Real.cos ε : ℂ) i.val)
      (fun i ↦ natDegree_arcTest _ _) (fun i ↦ monic_arcTest _ _) ?_ ?_
    · intro z hz hzs
      obtain ⟨θ, hθ, rfl⟩ := exists_arcPoint_of_re_le hε0.le hz hzs
      exact hAs θ hθ
    · intro i z hz
      exact norm_arcTest_global hε0.le hε1 hz i.val
    · intro i z hz hzs
      exact norm_arcTest_offArc hε0.le hε1 hz (le_of_lt (lt_of_not_ge hzs)) i.val

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- After at most `D-1` equal end deletions, a word with zero consecutive order-`D`
Hankel determinants is zero or has a minimal regular monic recurrence of order below `D`.
The stronger bound `natDegree + t < D` records the loss in order during trimming. -/
theorem symmetric_trimming (x : ℕ → K) (D L : ℕ) (hL : 2 * D + 1 ≤ L)
    (hzero : ∀ k, k + 2 * D ≤ L + 1 → hankelDet x k D = 0) :
    ∃ t, t < D ∧
      ((∀ k, t ≤ k → k < L - t → x k = 0) ∨
        ∃ P : K[X], P.Monic ∧ P.coeff 0 ≠ 0 ∧ 0 < P.natDegree ∧ P.natDegree + t < D ∧
          PolynomialRecurrenceOn x P t (L - t) ∧
          (∀ k, t ≤ k → k + 2 * P.natDegree ≤ L - t + 1 →
            hankelDet x k P.natDegree ≠ 0) ∧
          (∀ Q : K[X], Q ≠ 0 → PolynomialRecurrenceOn x Q t (L - t) →
            P.natDegree ≤ Q.natDegree)) := by
  obtain ⟨t, ht, hz | ⟨d, hd0, hdt, hB, hnext⟩⟩ := exists_trimmed_hankel_rank x D L hL hzero
  · exact ⟨t, ht, Or.inl hz⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd0)
    have hlen : t + 2 * (d + 1) + 1 ≤ L - t := by omega
    obtain ⟨c, hc⟩ := exists_recurrenceOn_of_hankel x (by omega) hB hnext
    have hc0 : c 0 ≠ 0 := recurrence_first_coeff_ne_zero x c
      (hB (t + 1) (by omega) (by omega)) (fun i ↦ hc (t + i.val) (by omega) (by omega))
    refine ⟨t, ht, Or.inr ⟨recurrencePolynomial c, monic_recurrencePolynomial c, ?_,
      ?_, ?_, polynomialRecurrenceOn_of_recurrenceOn x c hc, ?_, ?_⟩⟩
    · have h := coeff_recurrencePolynomial_lt c 0
      change (recurrencePolynomial c).coeff 0 = -c 0 at h
      rw [h]
      exact neg_ne_zero.mpr hc0
    · rw [natDegree_recurrencePolynomial]
      omega
    · rwa [natDegree_recurrencePolynomial]
    · simpa only [natDegree_recurrencePolynomial] using hB
    · intro Q hQ hQrec
      rw [natDegree_recurrencePolynomial]
      exact degree_ge_of_polynomialRecurrenceOn x (by omega) (hB t le_rfl (by omega)) Q hQ hQrec

/-- For a word with no zero entries, only the regular recurrence alternative can occur. -/
theorem symmetric_trimming_nonzero (x : ℕ → K) (D L : ℕ) (hL : 2 * D + 1 ≤ L)
    (hx : ∀ k, k < L → x k ≠ 0)
    (hzero : ∀ k, k + 2 * D ≤ L + 1 → hankelDet x k D = 0) :
    ∃ t, t < D ∧ ∃ P : K[X], P.Monic ∧ P.coeff 0 ≠ 0 ∧
      0 < P.natDegree ∧ P.natDegree + t < D ∧ PolynomialRecurrenceOn x P t (L - t) ∧
      (∀ k, t ≤ k → k + 2 * P.natDegree ≤ L - t + 1 → hankelDet x k P.natDegree ≠ 0) ∧
      (∀ Q : K[X], Q ≠ 0 → PolynomialRecurrenceOn x Q t (L - t) →
        P.natDegree ≤ Q.natDegree) := by
  obtain ⟨t, ht, hz | hP⟩ := symmetric_trimming x D L hL hzero
  · exact False.elim (hx t (by omega) (hz t le_rfl (by omega)))
  · exact ⟨t, ht, hP⟩

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix

theorem map_hankelDet {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (x : ℕ → K) (k d : ℕ) : f (hankelDet x k d) = hankelDet (fun j ↦ f (x j)) k d := by
  unfold hankelDet
  rw [f.map_det]
  rfl

/-- Integer-valued rational coefficients matching a polynomial inherit its zero Hankel
determinants on the entire matched block. -/
theorem hankel_zero_of_small_arc {d : ℕ} (hd : 3 ≤ d) (A : ℂ[X]) (x : ℕ → ℚ)
    (s L : ℕ) {W η ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ W)
    (hAs : ∀ θ : ℝ, |θ| ≤ ε → ‖A.eval (arcPoint θ)‖ ≤ η)
    (hη : η ≤ W * Real.exp (-(2 * ε + ε ^ 2 / 4) * d))
    (hlog : (d : ℝ) * Real.log (8 * W) < ε ^ 2 * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 8)
    (hcoeff : ∀ j, j < L → A.coeff (s + j) = (x j : ℂ))
    (hint : ∀ j, j < L → ∃ z : ℤ, x j = z) :
    ∀ k, k + 2 * d ≤ L + 1 → hankelDet x k d = 0 := by
  intro k hk
  have hindex (i j : Fin d) : k + i.val + j.val < L := by omega
  have hentries (i j : Fin d) : A.coeff (s + k + i.val + j.val) = (x (k + i.val + j.val) : ℂ) := by
    rw [show s + k + i.val + j.val = s + (k + i.val + j.val) by omega]
    exact hcoeff _ (hindex i j)
  have hdet := small_arc_integer_hankel_det_eq_zero hd A (s + k) hε0 hε1 hA hAs hη hlog
    (fun i j ↦ ?_)
  · have he : coefficientHankel A (s + k) d =
        hankel (fun j ↦ (x j : ℂ)) k d := by
      ext i j
      exact hentries i j
    rw [he] at hdet
    have h := map_hankelDet (Rat.castHom ℂ) x k d
    change ((hankelDet x k d : ℚ) : ℂ) = hankelDet (fun j ↦ (x j : ℂ)) k d at h
    rw [show hankelDet (fun j ↦ (x j : ℂ)) k d = 0 from hdet] at h
    exact_mod_cast h
  · obtain ⟨z, hz⟩ := hint _ (hindex i j)
    refine ⟨z, ?_⟩
    rw [hentries i j, hz]
    norm_cast

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset

/-- The integer grid points in a real interval, within the Boolean weight grid. -/
noncomputable def gridInterval (n : ℕ) (a b : ℝ) : Finset (Fin (n + 1)) := by
  classical
  exact univ.filter (fun k ↦ a ≤ k.val ∧ (k.val : ℝ) ≤ b)

theorem mem_gridInterval {n : ℕ} {a b : ℝ} {k : Fin (n + 1)} :
    k ∈ gridInterval n a b ↔ a ≤ k.val ∧ (k.val : ℝ) ≤ b := by
  simp [gridInterval]

theorem image_gridInterval {n : ℕ} {a b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ n) :
    (gridInterval n a b).image Fin.val = Finset.Icc ⌈a⌉₊ ⌊b⌋₊ := by
  ext k
  constructor
  · rintro hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact (Nat.cast_mem_Icc_iff hb0).mp (mem_gridInterval.mp hj)
  · intro hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2.trans (Nat.floor_le_of_le hb)
    refine Finset.mem_image.mpr ⟨⟨k, by omega⟩, ?_, rfl⟩
    exact mem_gridInterval.mpr ((Nat.cast_mem_Icc_iff hb0).mpr hk)

theorem card_gridInterval {n : ℕ} {a b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ n) :
    (gridInterval n a b).card = ⌊b⌋₊ + 1 - ⌈a⌉₊ := by
  have hcard := Finset.card_image_of_injective (gridInterval n a b) Fin.val_injective
  rw [image_gridInterval hb0 hb, Nat.card_Icc] at hcard
  exact hcard.symm

theorem card_gridInterval_cast {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    ((gridInterval n a b).card : ℝ) = (⌊b⌋₊ : ℝ) + 1 - ⌈a⌉₊ := by
  have hceil : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1 :=
    (Nat.ceil_mono hab).trans (Nat.ceil_le_floor_add_one b)
  rw [card_gridInterval (ha.trans hab) hb, Nat.cast_sub hceil]
  simp

/-- Rounding loses at most one point compared with the real interval length. -/
theorem card_gridInterval_bounds {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ n) :
    b - a - 1 ≤ ((gridInterval n a b).card : ℝ) ∧
      ((gridInterval n a b).card : ℝ) ≤ b - a + 1 := by
  rw [card_gridInterval_cast ha hab hb]
  constructor
  · have hf := Nat.lt_floor_add_one b
    have hc := Nat.ceil_lt_add_one ha
    linarith
  · have hf := Nat.floor_le (ha.trans hab)
    have hc := Nat.le_ceil a
    linarith

theorem centralWindow_eq_gridInterval (n r : ℕ) :
    centralWindow n r =
      gridInterval n ((n : ℝ) / 2 - n * tiltWidth n r / 4)
        ((n : ℝ) / 2 + n * tiltWidth n r / 4) := by
  ext k
  rw [mem_centralWindow, mem_gridInterval, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem centralWindow_endpoints {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    0 ≤ (n : ℝ) / 2 - n * tiltWidth n r / 4 ∧
      (n : ℝ) / 2 - n * tiltWidth n r / 4 ≤ (n : ℝ) / 2 + n * tiltWidth n r / 4 ∧
      (n : ℝ) / 2 + n * tiltWidth n r / 4 ≤ n := by
  have hτ := tiltWidth_mem hn hr
  have hτn := mul_le_mul_of_nonneg_left hτ.2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hτ0 := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hτ.1
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem card_centralWindow_bounds {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    (n : ℝ) * tiltWidth n r / 2 - 1 ≤ (centralWindow n r).card ∧
      ((centralWindow n r).card : ℝ) ≤ n * tiltWidth n r / 2 + 1 := by
  obtain ⟨ha, hab, hb⟩ := centralWindow_endpoints hn hr
  have h := card_gridInterval_bounds ha hab hb
  rw [← centralWindow_eq_gridInterval] at h
  constructor <;> linarith [h.1, h.2]

/-- The first integer in the real central interval, even if that interval has no grid point. -/
noncomputable def centralStart (n r : ℕ) : ℕ :=
  ⌈(n : ℝ) / 2 - n * tiltWidth n r / 4⌉₊

theorem centralStart_add_card {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    centralStart n r + (centralWindow n r).card =
      ⌊(n : ℝ) / 2 + n * tiltWidth n r / 4⌋₊ + 1 := by
  obtain ⟨ha, hab, hb⟩ := centralWindow_endpoints hn hr
  have hc := (Nat.ceil_mono hab).trans (Nat.ceil_le_floor_add_one _)
  rw [centralWindow_eq_gridInterval, card_gridInterval (ha.trans hab) hb, centralStart]
  omega

/-- The central window is an actual consecutive block, with its exact start and length. -/
theorem centralWindow_contiguous {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (k : Fin (n + 1)) :
    k ∈ centralWindow n r ↔
      centralStart n r ≤ k.val ∧ k.val < centralStart n r + (centralWindow n r).card := by
  obtain ⟨ha, hab, _⟩ := centralWindow_endpoints hn hr
  rw [centralStart_add_card hn hr, centralStart, centralWindow_eq_gridInterval, mem_gridInterval]
  have h := Nat.cast_mem_Icc_iff (n := k.val)
    (a := (n : ℝ) / 2 - n * tiltWidth n r / 4) (ha.trans hab)
  simpa only [Set.mem_Icc, Finset.mem_Icc, Nat.lt_succ_iff] using h

theorem centralStart_add_card_le {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    centralStart n r + (centralWindow n r).card ≤ n + 1 := by
  rw [centralStart_add_card hn hr]
  exact Nat.add_le_add_right (Nat.floor_le_of_le (centralWindow_endpoints hn hr).2.2) 1

/-- Exact centering, including the parity of the integer grid. -/
theorem centralWindow_centered {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    2 * centralStart n r + (centralWindow n r).card = n + 1 := by
  obtain ⟨ha, hab, _⟩ := centralWindow_endpoints hn hr
  let a : ℝ := (n : ℝ) / 2 - n * tiltWidth n r / 4
  let b : ℝ := (n : ℝ) / 2 + n * tiltWidth n r / 4
  have habsum : a + b = n := by dsimp [a, b]; ring
  have hca := Nat.le_ceil a
  have hcb := Nat.ceil_lt_add_one ha
  have hfa := Nat.floor_le (ha.trans hab)
  have hfb := Nat.lt_floor_add_one b
  change (⌈a⌉₊ : ℝ) < a + 1 at hcb
  change (⌊b⌋₊ : ℝ) ≤ b at hfa
  have hlow : n < ⌈a⌉₊ + ⌊b⌋₊ + 1 := by exact_mod_cast (by linarith : (n : ℝ) < ⌈a⌉₊ + ⌊b⌋₊ + 1)
  have hupp : ⌈a⌉₊ + ⌊b⌋₊ < n + 1 := by exact_mod_cast (by linarith : (⌈a⌉₊ : ℝ) + ⌊b⌋₊ < n + 1)
  have hsum : ⌈a⌉₊ + ⌊b⌋₊ = n := by omega
  have h := centralStart_add_card hn hr
  change centralStart n r + (centralWindow n r).card = ⌊b⌋₊ + 1 at h
  change ⌈a⌉₊ + ⌊b⌋₊ = n at hsum
  change 2 * ⌈a⌉₊ + (centralWindow n r).card = n + 1
  change ⌈a⌉₊ + (centralWindow n r).card = ⌊b⌋₊ + 1 at h
  omega

/-- An elementary hyperbolic estimate used for the upper block-length bound. -/
theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ ↦ y * Real.cosh y - Real.sinh y)
      (y * Real.sinh y) y := by
    convert ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub
      (Real.hasDerivAt_sinh y) using 1 <;> try with_reducible_and_instances rfl
    · rfl
    · simp only [id_eq, one_mul]
      ring
  have hm : MonotoneOn (fun y : ℝ ↦ y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (by fun_prop)
      (fun y _ ↦ (hd y).hasDerivWithinAt)
    intro y hy
    have hy0 : 0 ≤ y := (show 0 < y by simpa using hy).le
    exact mul_nonneg hy0 (Real.sinh_nonneg_iff.mpr hy0)
  have h := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (div_le_iff₀ (Real.cosh_pos x)).mpr
  simpa using h

theorem tiltWidth_le_half_radius (n r : ℕ) :
    tiltWidth n r ≤ smallArcRadius n r / 2 :=
  tanh_le_self (div_nonneg (smallArcRadius_nonneg n r) (by norm_num))

theorem mul_smallArcRadius {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (n : ℝ) * smallArcRadius n r = Real.exp (-(3 / 2 : ℝ)) * Real.sqrt ((n : ℝ) * r) := by
  calc
    _ = Real.sqrt n * (Real.sqrt n * smallArcRadius n r) := by
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    _ = Real.sqrt n * (Real.exp (-(3 / 2 : ℝ)) * Real.sqrt r) := by
      rw [sqrt_mul_smallArcRadius hn r]
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg n)]; ring

/-- The explicit lower bound in `eq:central-window-length`. -/
theorem card_centralWindow_lower {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    Real.exp (-(3 / 2 : ℝ)) / 8 * Real.sqrt ((n : ℝ) * r) - 1 ≤
      (centralWindow n r).card := by
  have hτ := mul_le_mul_of_nonneg_left (quarter_radius_le_tiltWidth hn hr)
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hmul := mul_smallArcRadius hn r
  have hcard := (card_centralWindow_bounds hn hr).1
  nlinarith

/-- A matching upper bound of order `√(nr)`, without asymptotic notation. -/
theorem card_centralWindow_upper {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    ((centralWindow n r).card : ℝ) ≤
      Real.exp (-(3 / 2 : ℝ)) / 4 * Real.sqrt ((n : ℝ) * r) + 1 := by
  have hτ := mul_le_mul_of_nonneg_left (tiltWidth_le_half_radius n r)
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hmul := mul_smallArcRadius hn r
  have hcard := (card_centralWindow_bounds hn hr).2
  nlinarith

/-- The window occupies at most a quarter of the grid once `n ≥ 8`. -/
theorem card_centralWindow_le_quarter {n r : ℕ} (hn : 8 ≤ n) (hr : r ≤ n) :
    ((centralWindow n r).card : ℝ) ≤ (n : ℝ) / 4 := by
  have hnr : (8 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have he : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := Real.add_one_le_exp (3 / 2 : ℝ)
    linarith
  have hs : Real.sqrt ((n : ℝ) * r) ≤ n := by
    calc
      _ ≤ Real.sqrt ((n : ℝ) * n) := Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (Nat.cast_nonneg n))
      _ = _ := Real.sqrt_mul_self (Nat.cast_nonneg n)
  have hp := mul_le_mul (div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 4)) hs
    (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ (1 / 2) / 4)
  have hc := card_centralWindow_upper (by omega : 0 < n) hr
  nlinarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

/-- The central sign word, extended by zero beyond the original profile grid. -/
noncomputable def centralSignWord {n : ℕ} (F : Profile n) (r k : ℕ) : ℚ :=
  if h : centralStart n r + k < n + 1 then signProfile F ⟨centralStart n r + k, h⟩ else 0

theorem centralSignWord_index {n r k : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (hk : k < (centralWindow n r).card) : centralStart n r + k < n + 1 := by
  have h := centralStart_add_card_le hn hr
  omega

theorem centralSignWord_sq {n r : ℕ} (F : Profile n) (hn : 0 < n) (hr : r ≤ n)
    {k : ℕ} (hk : k < (centralWindow n r).card) : centralSignWord F r k ^ 2 = 1 := by
  rw [centralSignWord, dite_eq_left (centralSignWord_index hn hr hk)]
  exact signProfile_sq F _

theorem centralSignWord_integer {n r : ℕ} (F : Profile n) (hn : 0 < n) (hr : r ≤ n)
    {k : ℕ} (hk : k < (centralWindow n r).card) : ∃ z : ℤ, centralSignWord F r k = z := by
  rw [centralSignWord, dite_eq_left (centralSignWord_index hn hr hk)]
  generalize hi : (⟨centralStart n r + k, centralSignWord_index hn hr hk⟩ : Fin (n + 1)) = i
  cases h : F i
  · exact ⟨-1, by norm_num [signProfile, h]⟩
  · exact ⟨1, by norm_num [signProfile, h]⟩

theorem centralPolynomial_coeff_signWord {n r : ℕ} (F : Profile n) (hn : 0 < n) (hr : r ≤ n)
    {k : ℕ} (hk : k < (centralWindow n r).card) :
    (centralPolynomial (fun i ↦ (signProfile F i : ℂ)) r).coeff (centralStart n r + k) =
      (centralSignWord F r k : ℂ) := by
  have hi := centralSignWord_index hn hr hk
  rw [centralSignWord, dite_eq_left hi]
  exact coeff_centralPolynomial _ ((centralWindow_contiguous hn hr ⟨_, hi⟩).mpr
    (by change centralStart n r ≤ centralStart n r + k ∧
          centralStart n r + k < centralStart n r + (centralWindow n r).card
        omega))

/-- The central sign block has vanishing order-`D` Hankel determinants whenever the
two explicit small-arc determinant conditions hold. -/
theorem centralSignWord_hankel_zero {n r D : ℕ} {F : Profile n} (hF : Nonconstant F)
    (hr0 : 0 < r) (hdef : r ≤ deficit F) (hD : 3 ≤ D)
    (hsmall : 3 * (n + 1 : ℝ) * Real.exp (-flatteningDecay * r) ≤
      4 * (n + 1 : ℝ) * Real.exp (-(2 * smallArcRadius n r + smallArcRadius n r ^ 2 / 4) * D))
    (hlog : (D : ℝ) * Real.log (8 * (4 * (n + 1 : ℝ))) <
      smallArcRadius n r ^ 2 * ((D : ℝ) - 1) * ((D : ℝ) - 2) / 8) :
    ∀ k, k + 2 * D ≤ (centralWindow n r).card + 1 → hankelDet (centralSignWord F r) k D = 0 := by
  have hr : r ≤ n := hdef.trans (Nat.sub_le _ _)
  have hn : 0 < n := hr0.trans_le hr
  have hε0 : 0 < smallArcRadius n r := by unfold smallArcRadius; positivity
  let A := centralPolynomial (fun i ↦ (signProfile F i : ℂ)) r
  refine hankel_zero_of_small_arc hD A (centralSignWord F r) (centralStart n r)
    (centralWindow n r).card hε0 (smallArcRadius_le_one hn hr) ?_ ?_ hsmall hlog ?_ ?_
  · intro z hz
    exact (norm_centralPolynomial_le hn hr _ (fun i ↦ (norm_complex_signProfile F i).le) hz).trans
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  · intro θ hθ
    exact norm_centralPolynomial_arc_le hn hr0 hr _ (fun i ↦ (norm_complex_signProfile F i).le)
      (complex_sign_moments hF hdef) hθ
  · exact fun j hj ↦ centralPolynomial_coeff_signWord F hn hr hj
  · exact fun j hj ↦ centralSignWord_integer F hn hr hj

/-- A minimal regular monic rational recurrence on a centered subblock of the sign word.
The cyclotomic and integral conclusions are not assumed here. -/
theorem exists_central_rational_recurrence {n r D : ℕ} {F : Profile n} (hF : Nonconstant F)
    (hr0 : 0 < r) (hdef : r ≤ deficit F) (hD : 3 ≤ D)
    (hL : 2 * D + 1 ≤ (centralWindow n r).card)
    (hsmall : 3 * (n + 1 : ℝ) * Real.exp (-flatteningDecay * r) ≤
      4 * (n + 1 : ℝ) * Real.exp (-(2 * smallArcRadius n r + smallArcRadius n r ^ 2 / 4) * D))
    (hlog : (D : ℝ) * Real.log (8 * (4 * (n + 1 : ℝ))) <
      smallArcRadius n r ^ 2 * ((D : ℝ) - 1) * ((D : ℝ) - 2) / 8) :
    ∃ t, t < D ∧ ∃ P : ℚ[X], P.Monic ∧ P.coeff 0 ≠ 0 ∧ 0 < P.natDegree ∧
      P.natDegree + t < D ∧
      PolynomialRecurrenceOn (centralSignWord F r) P t ((centralWindow n r).card - t) ∧
      (∀ k, t ≤ k → k + 2 * P.natDegree ≤ (centralWindow n r).card - t + 1 →
        hankelDet (centralSignWord F r) k P.natDegree ≠ 0) ∧
      (∀ Q : ℚ[X], Q ≠ 0 →
        PolynomialRecurrenceOn (centralSignWord F r) Q t ((centralWindow n r).card - t) →
        P.natDegree ≤ Q.natDegree) := by
  apply symmetric_trimming_nonzero (centralSignWord F r) D (centralWindow n r).card hL
  · intro k hk hz
    have hr : r ≤ n := hdef.trans (Nat.sub_le _ _)
    have h := centralSignWord_sq F (hr0.trans_le hr) hr hk
    rw [hz, zero_pow (by decide)] at h
    exact zero_ne_one h
  · exact centralSignWord_hankel_zero hF hr0 hdef hD hsmall hlog

end SymBoolFunc

end

section

namespace SymBoolFunc

theorem arcDeterminantSize_ge_four (W ε : ℝ) : 4 ≤ arcDeterminantSize W ε := by
  unfold arcDeterminantSize
  omega

theorem arcDeterminantSize_log_condition (W : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (arcDeterminantSize W ε : ℝ) * Real.log (8 * W) <
      ε ^ 2 * ((arcDeterminantSize W ε : ℝ) - 1) *
        ((arcDeterminantSize W ε : ℝ) - 2) / 8 := by
  let d : ℝ := arcDeterminantSize W ε
  have hd4 : 4 ≤ d := by
    dsimp only [d]
    exact_mod_cast arcDeterminantSize_ge_four W ε
  have hd0 : 0 < d := by linarith
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hceil := Nat.le_ceil (32 / ε ^ 2 * Real.log (8 * W))
  have hlt : 32 / ε ^ 2 * Real.log (8 * W) < d := by
    apply hceil.trans_lt
    dsimp only [d, arcDeterminantSize]
    push_cast
    linarith
  have hdiv : 32 * Real.log (8 * W) / ε ^ 2 < d := by convert hlt using 1; ring
  have hbound := (div_lt_iff₀ hεsq).mp hdiv
  have hmul := mul_lt_mul_of_pos_left hbound hd0
  have hquad : d ^ 2 ≤ 4 * (d - 1) * (d - 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd4) hd0.le]
  have hmul₂ := mul_le_mul_of_nonneg_left hquad hεsq.le
  change d * Real.log (8 * W) < ε ^ 2 * (d - 1) * (d - 2) / 8
  calc
    _ < ε ^ 2 * d ^ 2 / 32 := by nlinarith
    _ ≤ _ := by nlinarith

theorem arcDeterminantSize_le {W ε : ℝ} (hW : 1 ≤ 8 * W) :
    (arcDeterminantSize W ε : ℝ) ≤ 5 + 32 / ε ^ 2 * Real.log (8 * W) := by
  have hx : 0 ≤ 32 / ε ^ 2 * Real.log (8 * W) := by
    exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (Real.log_nonneg hW)
  have h := Nat.ceil_lt_add_one hx
  dsimp only [arcDeterminantSize]
  push_cast
  linarith

theorem central_small_condition_of_decay {n r D : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hdecay : 3 * ε * D ≤ flatteningDecay * r) :
    3 * (n + 1 : ℝ) * Real.exp (-flatteningDecay * r) ≤
      4 * (n + 1 : ℝ) * Real.exp (-(2 * ε + ε ^ 2 / 4) * D) := by
  have he : (2 * ε + ε ^ 2 / 4) * D ≤ flatteningDecay * r := by
    have h : 2 * ε + ε ^ 2 / 4 ≤ 3 * ε := by nlinarith
    exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg D)).trans hdecay
  apply mul_le_mul
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  · apply Real.exp_le_exp.mpr
    nlinarith
  · exact Real.exp_nonneg _
  · positivity

/-- The same decay budget leaves much more than enough room for symmetric trimming. -/
theorem centralWindow_length_of_decay {n r D : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (hr0 : 0 < r) (hD : 1 ≤ D)
    (hdecay : 3 * smallArcRadius n r * D ≤ flatteningDecay * r) :
    8 * D + 1 ≤ (centralWindow n r).card := by
  have he0 : 0 < smallArcRadius n r := by unfold smallArcRadius; positivity
  have hs := smallArcRadius_sq hn r
  have hκ : Real.exp (-(3 / 2 : ℝ)) ^ 2 = 256 * flatteningDecay := by
    unfold flatteningDecay
    ring
  rw [hκ] at hs
  have hsize : 768 * (D : ℝ) ≤ n * smallArcRadius n r := by
    apply (mul_le_mul_iff_left₀ he0).mp
    nlinarith
  have hcard := card_centralWindow_lower hn hr
  have heq := mul_smallArcRadius hn r
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hbound : (8 * D + 1 : ℝ) ≤ (centralWindow n r).card := by nlinarith
  exact_mod_cast hbound

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Asymptotics Polynomial
open scoped Topology

theorem centralDeterminantSize_ge_four (n r : ℕ) : 4 ≤ centralDeterminantSize n r :=
  arcDeterminantSize_ge_four _ _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Filter

theorem centralDeterminantSize_le_degree_bound {n r : ℕ} (hn : 2 ≤ n) (hr0 : 0 < r)
    (hr : r ≤ n) : (centralDeterminantSize n r : ℝ) ≤
      centralDegreeConstant * ((n : ℝ) / r) * Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
  have hnr : (1 : ℝ) ≤ n / r := (le_div_iff₀ hr').mpr
    (by simpa only [one_mul] using (Nat.cast_le.mpr hr : (r : ℝ) ≤ n))
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogn := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2
  have hlog : Real.log (32 * (n + 1 : ℝ)) ≤ 7 * Real.log n := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 32 * (n + 1 : ℝ))
      (show 32 * (n + 1 : ℝ) ≤ 64 * n by linarith)
    rw [Real.log_mul (by norm_num : (64 : ℝ) ≠ 0) hn0.ne'] at h
    have h64 : Real.log 64 = 6 * Real.log 2 := by
      simpa only [show (2 : ℝ) ^ 6 = 64 by norm_num, Nat.cast_ofNat] using Real.log_pow 2 6
    rw [h64] at h
    linarith
  have hinv : 32 / smallArcRadius n r ^ 2 =
      (32 / Real.exp (-(3 / 2 : ℝ)) ^ 2) * ((n : ℝ) / r) := by
    unfold smallArcRadius
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hD := arcDeterminantSize_le (ε := smallArcRadius n r)
    (W := 4 * (n + 1 : ℝ)) (by nlinarith)
  rw [hinv] at hD
  have hlog' : Real.log (8 * (4 * (n + 1 : ℝ))) ≤ 7 * Real.log n := by
    simpa only [← mul_assoc, show (8 : ℝ) * 4 = 32 by norm_num] using hlog
  have hprod := mul_le_mul_of_nonneg_left hlog'
    (by positivity : 0 ≤ (32 / Real.exp (-(3 / 2 : ℝ)) ^ 2) * ((n : ℝ) / r))
  have hbase := mul_le_mul_of_nonneg_right hnr (by linarith : 0 ≤ Real.log n)
  change (arcDeterminantSize (4 * (n + 1 : ℝ)) (smallArcRadius n r) : ℝ) ≤ _
  unfold centralDegreeConstant
  rw [show 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 =
    7 * (32 / Real.exp (-(3 / 2 : ℝ)) ^ 2) by ring]
  nlinarith

theorem exists_rationalCentralBlock__sol {n r : ℕ} {F : Profile n} (hF : Nonconstant F)
    (hn8 : 8 ≤ n) (hr0 : 0 < r) (hdef : r ≤ deficit F)
    (hdecay : 3 * smallArcRadius n r * centralDeterminantSize n r ≤ flatteningDecay * r) :
    Nonempty (RationalCentralBlock F r) := by
  have hr : r ≤ n := hdef.trans (Nat.sub_le _ _)
  have hn : 0 < n := by omega
  have hD := centralDeterminantSize_ge_four n r
  have hL := centralWindow_length_of_decay hn hr hr0 (by omega) hdecay
  obtain ⟨t, ht, P, hmonic, hregular, hd, hdt, hrec, hnonzero, hminimal⟩ :=
    exists_central_rational_recurrence hF hr0 hdef (by omega) (by omega)
      (central_small_condition_of_decay (smallArcRadius_nonneg _ _)
        (smallArcRadius_le_one hn hr) hdecay)
      (arcDeterminantSize_log_condition _ (by unfold smallArcRadius; positivity))
  let L := (centralWindow n r).card
  let B := L - 2 * t
  have htrim : 2 * t ≤ L := by omega
  have hshift : t + B = L - t := by omega
  let x := fun k ↦ centralSignWord F r (t + k)
  refine ⟨{
    start := centralStart n r + t
    length := B
    word := x
    polynomial := P
    analyticPolynomial := centralPolynomial (fun k ↦ (signProfile F k : ℂ)) r
    centered := ?_
    length_lower := ?_
    length_upper := ?_
    monic := hmonic
    regular := hregular
    degree_pos := hd
    degree_bound := ?_
    recurrence := ?_
    nonsingular := ?_
    minimal := ?_
    profile_agreement := ?_
    analytic_degree := natDegree_centralPolynomial_le _ _
    coefficient_agreement := ?_
    global_bound := ?_
    arc_bound := ?_
  }⟩
  · have hc := centralWindow_centered hn hr
    omega
  · have hc := card_centralWindow_lower hn hr
    have hb : (L : ℝ) + 1 ≤ 4 * B := by
      exact_mod_cast (show L + 1 ≤ 4 * B by omega)
    change Real.exp (-(3 / 2 : ℝ)) / 8 * Real.sqrt ((n : ℝ) * r) - 1 ≤ (L : ℝ) at hc
    linarith
  · have hb : B ≤ (centralWindow n r).card := Nat.sub_le _ _
    exact (Nat.cast_le.mpr hb).trans (card_centralWindow_le_quarter hn8 hr)
  · exact (Nat.cast_le.mpr (show P.natDegree ≤ centralDeterminantSize n r by omega)).trans
      (centralDeterminantSize_le_degree_bound (by omega) hr0 hr)
  · apply (polynomialRecurrenceOn_shift _ _ t B).mpr
    rwa [hshift]
  · rw [hankelDet_shift, Nat.add_zero]
    exact hnonzero t le_rfl (by omega)
  · intro Q hQ hQrec
    apply hminimal Q hQ
    have h := (polynomialRecurrenceOn_shift _ _ t B).mp hQrec
    rwa [hshift] at h
  · intro k hk
    have hk' : t + k < (centralWindow n r).card := by omega
    have hi := centralSignWord_index hn hr hk'
    refine ⟨by omega, ?_⟩
    dsimp only [x]
    rw [centralSignWord, dite_eq_left hi]
    simp only [Nat.add_assoc]
  · intro k hk
    have hk' : t + k < (centralWindow n r).card := by omega
    simpa only [Nat.add_assoc] using centralPolynomial_coeff_signWord F hn hr hk'
  · intro z hz
    have h := norm_centralPolynomial_le hn hr _ (fun k ↦ (norm_complex_signProfile F k).le) hz
    exact h.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  · intro θ hθ
    exact norm_centralPolynomial_arc_le hn hr0 hr _ (fun k ↦ (norm_complex_signProfile F k).le)
      (complex_sign_moments hF hdef) hθ

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.exists_rationalCentralBlock__sol := @SymBoolFunc.exists_rationalCentralBlock__sol

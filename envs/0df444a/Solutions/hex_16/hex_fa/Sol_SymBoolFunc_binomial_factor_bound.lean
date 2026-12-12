-- Prove2me | solution 1 for SymBoolFunc.binomial_factor_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:11.610607+00:00
-- url     : https://prove2.me/submissions/fe443fe4-0c08-44bd-b52d-07e858ce2251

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

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset MeasureTheory ProbabilityTheory Set
open scoped unitInterval ProbabilityTheory

/-- Hoeffding's lemma for one Bernoulli trial, in explicit scalar form. -/
theorem bernoulli_exp_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8) := by
  let q : I := ⟨p, hp⟩
  let μ := bernoulliMeasure (1 : ℝ) 0 q
  have hb : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q measurableSet_Icc.compl
      (by simp) (by simp)
  have hm : (∫ x, x ∂μ) = p := by
    simp [μ, integral_bernoulliMeasure, q]
  have h := hasSubgaussianMGF_of_mem_Icc (X := fun x : ℝ ↦ x)
    (by fun_prop : AEMeasurable (fun x : ℝ ↦ x) μ) hb
  have hbound := h.mgf_le t
  rw [hm] at hbound
  convert hbound using 1 <;>
    norm_num [mgf, μ, integral_bernoulliMeasure, q, neg_mul]; ring

/-- Exact centered moment-generating formula for a binomial distribution. -/
theorem binomial_exp_sum_centered (n : ℕ) (p t : ℝ) :
    (∑ k : Fin (n + 1), binomialWeight n k.val p * Real.exp (t * (k.val - n * p))) =
      (p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p)) ^ n := by
  rw [add_pow, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [binomialWeight_eq, mul_pow, mul_pow]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have he : (k.val : ℝ) * (t * (1 - p)) + ((n - k.val : ℕ) : ℝ) * (-t * p) =
      t * (k.val - n * p) := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
    ring
  rw [← he, Real.exp_add]
  ring

theorem binomial_exp_sum_le (n : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (∑ k : Fin (n + 1), binomialWeight n k.val p * Real.exp (t * (k.val - n * p))) ≤
      Real.exp (n * t ^ 2 / 8) := by
  rw [binomial_exp_sum_centered]
  calc
    _ ≤ (Real.exp (t ^ 2 / 8)) ^ n := by
      gcongr
      · exact add_nonneg (mul_nonneg hp.1 (Real.exp_nonneg _))
          (mul_nonneg (sub_nonneg.mpr hp.2) (Real.exp_nonneg _))
      · exact bernoulli_exp_le hp t
    _ = Real.exp (n * t ^ 2 / 8) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- A finite-sum Chernoff bound, with the exponential parameter allowed either sign. -/
theorem binomial_chernoff {n : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (s : Finset ℕ) (hs : s ⊆ Finset.range (n + 1)) (t u : ℝ)
    (hevent : ∀ k ∈ s, t * u ≤ t * (k - n * p)) :
    (∑ k ∈ s, binomialWeight n k p) ≤ Real.exp (n * t ^ 2 / 8 - t * u) := by
  have hmul : Real.exp (t * u) * (∑ k ∈ s, binomialWeight n k p) ≤
      Real.exp (n * t ^ 2 / 8) := by
    calc
      _ = ∑ k ∈ s, binomialWeight n k p * Real.exp (t * u) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ ∑ k ∈ s, binomialWeight n k p * Real.exp (t * (k - n * p)) := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hevent k hk))
          (binomialWeight_nonneg n k hp)
      _ ≤ ∑ k ∈ Finset.range (n + 1),
          binomialWeight n k p * Real.exp (t * (k - n * p)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hs
        intro k _ _
        exact mul_nonneg (binomialWeight_nonneg n k hp) (Real.exp_nonneg _)
      _ ≤ Real.exp (n * t ^ 2 / 8) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact binomial_exp_sum_le n hp t
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rwa [mul_comm]

/-- The left-tail bound with Hoeffding's exact exponent. -/
theorem binomial_lower_tail_bound {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (s : Finset ℕ) (hs : s ⊆ Finset.range (n + 1))
    {u : ℝ} (hu : 0 ≤ u) (hevent : ∀ k ∈ s, (k : ℝ) - n * p ≤ -u) :
    (∑ k ∈ s, binomialWeight n k p) ≤ Real.exp (-2 * u ^ 2 / n) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht : -4 * u / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hnr.le
  have h := binomial_chernoff hp s hs (-4 * u / n) (-u)
    (fun k hk ↦ mul_le_mul_of_nonpos_left (hevent k hk) ht)
  convert h using 1
  congr 1
  field_simp
  ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset

theorem log_choose_endpoint_le {n t u : ℕ} (hn : 0 < n) (heq : 2 * t + u = n) :
    Real.log (n.choose t) ≤ (n : ℝ) * Real.log 2 - (u : ℝ) ^ 2 / (2 * n) := by
  have ht : t ≤ n := by omega
  have hnR : (2 : ℝ) * t + u = n := by exact_mod_cast heq
  have hb := binomial_lower_tail_bound hn (p := (1 / 2 : ℝ)) (by norm_num) {t}
    (by simpa using (show t < n + 1 by omega))
    (u := (u : ℝ) / 2) (by positivity) (by
      intro k hk
      have hk' : k = t := mem_singleton.mp hk
      rw [hk']
      linarith)
  simp only [sum_singleton, binomialWeight_eq,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hb
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le ht] at hb
  have hc : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos ht
  have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have he := Real.log_le_log (mul_pos hc hp) hb
  have hl : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
  rw [Real.log_mul hc.ne' hp.ne', Real.log_pow, hl, Real.log_exp] at he
  have hid : -2 * ((u : ℝ) / 2) ^ 2 / n = -(u : ℝ) ^ 2 / (2 * n) := by ring
  rw [hid] at he
  simp only [mul_neg, neg_div] at he
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Complex
open scoped Real

theorem choose_add_one_le_two_pow {n t : ℕ} (ht : t < n) : n.choose t + 1 ≤ 2 ^ n := by
  rw [← Nat.sum_range_choose]
  have hsub : ({t, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  have := Finset.sum_le_sum_of_subset (f := fun k ↦ n.choose k) hsub
  rw [Finset.sum_pair (by omega), Nat.choose_self] at this
  exact this

/-- The characterizing properties of the defect angle in Definition `def:defect-angle`. -/
theorem defectAngle_spec {n t : ℕ} (ht : 2 * t < n) :
    0 < defectAngle n t ∧ defectAngle n t < π ∧
      (2 * Real.cos (defectAngle n t / 2)) ^ n = n.choose t := by
  have hn : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hC1 : (1 : ℝ) ≤ n.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have hC2 : (n.choose t : ℝ) < 2 ^ n := by
    have := choose_add_one_le_two_pow (n := n) (t := t) (by omega)
    have h : ((n.choose t + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h; linarith
  set r := (n.choose t : ℝ) ^ (1 / (n : ℝ)) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hC1 (by positivity)
  have hr2 : r < 2 := by
    have h2 : ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 2 := by
      rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) hn.ne']
    rw [← h2]
    exact Real.rpow_lt_rpow (by positivity) hC2 (by positivity)
  have hv0 : 0 < r / 2 := by linarith
  have hv1 : r / 2 < 1 := by linarith
  have hhalf : defectAngle n t / 2 = Real.arccos (r / 2) := by
    rw [defectAngle, ← hr]; ring
  refine ⟨?_, ?_, ?_⟩
  · have := Real.arccos_pos.mpr hv1
    rw [defectAngle, ← hr]; linarith
  · have := Real.arccos_lt_pi_div_two.mpr hv0
    rw [defectAngle, ← hr]; linarith
  · rw [hhalf, Real.cos_arccos (by linarith) hv1.le, show 2 * (r / 2) = r by ring, hr, one_div,
      Real.rpow_inv_natCast_pow (by positivity) hn.ne']

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

/-- Equation `eq:binomial-factor-bound`: `C(n,t) max(1, u/x₀)^D ≤ (2 cos(α/2))^n` for
`x₀ = (4/3) n α`, `D ≤ x₀²/(2n)` and `α ≤ α_t`. -/
theorem binomial_factor_bound__sol {t : ℕ} (h2t : 2 * t < n) {α : ℝ} {D : ℕ} (hα0 : 0 < α)
    (hα : α ≤ defectAngle n t) (hD : (D : ℝ) ≤ (4 / 3 * n * α) ^ 2 / (2 * n)) (hα1 : α ≤ 1) :
    (n.choose t : ℝ) * max 1 (((n - 2 * t : ℕ) : ℝ) / (4 / 3 * n * α)) ^ D ≤
      (2 * Real.cos (α / 2)) ^ n := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hαt0, hαtπ, hspec⟩ := defectAngle_spec h2t
  set x₀ := 4 / 3 * n * α with hx₀
  have hx₀0 : 0 < x₀ := by positivity
  set u : ℝ := ((n - 2 * t : ℕ) : ℝ) with hu
  have hcos : Real.cos (defectAngle n t / 2) ≤ Real.cos (α / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hcos0 : 0 ≤ Real.cos (defectAngle n t / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).le
  by_cases hux : u ≤ x₀
  · rw [max_eq_left ((div_le_one hx₀0).mpr hux), one_pow, mul_one, ← hspec]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  · push Not at hux
    rw [max_eq_right ((one_le_div hx₀0).mpr hux.le)]
    -- Hoeffding
    have hH := log_choose_endpoint_le (t := t) (u := n - 2 * t) hn (by omega)
    have hC : (n.choose t : ℝ) ≤ Real.exp (n * Real.log 2 - u ^ 2 / (2 * n)) := by
      rw [← Real.exp_log (by exact_mod_cast Nat.choose_pos (by omega) : (0 : ℝ) < n.choose t)]
      exact Real.exp_le_exp.mpr hH
    -- the power
    have hpow : (u / x₀) ^ D ≤ Real.exp ((u ^ 2 - x₀ ^ 2) / (2 * n)) := by
      have hlog : Real.log (u / x₀) ≤ u / x₀ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) hx₀0)
      have h1 : (D : ℝ) * Real.log (u / x₀) ≤ (u ^ 2 - x₀ ^ 2) / (2 * n) := by
        have hl0 : 0 ≤ Real.log (u / x₀) := Real.log_nonneg ((one_le_div hx₀0).mpr hux.le)
        calc (D : ℝ) * Real.log (u / x₀) ≤ x₀ ^ 2 / (2 * n) * (u / x₀ - 1) :=
              mul_le_mul hD hlog hl0 (by positivity)
          _ = x₀ * (u - x₀) / (2 * n) := by field_simp
          _ ≤ (u ^ 2 - x₀ ^ 2) / (2 * n) := by
              rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith
      rw [← Real.exp_log (pow_pos (div_pos (by linarith) hx₀0) D), Real.log_pow]
      exact Real.exp_le_exp.mpr h1
    -- the cosine
    have hcosα : Real.exp (-(x₀ ^ 2 / (2 * n ^ 2))) ≤ Real.cos (α / 2) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := α / 2)
      have hy : x₀ ^ 2 / (2 * n ^ 2) = 8 / 9 * α ^ 2 := by rw [hx₀]; field_simp; ring
      rw [hy]
      have h2 : Real.exp (-(8 / 9 * α ^ 2)) ≤ 1 / (1 + 8 / 9 * α ^ 2) := by
        have he := Real.add_one_le_exp (8 / 9 * α ^ 2)
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 : 1 / (1 + 8 / 9 * α ^ 2) ≤ 1 - (α / 2) ^ 2 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hα2 : α ^ 2 ≤ 1 := by nlinarith
        have hα4 : α ^ 2 * α ^ 2 ≤ α ^ 2 := by nlinarith [sq_nonneg α]
        nlinarith [sq_nonneg α]
      linarith
    calc (n.choose t : ℝ) * (u / x₀) ^ D ≤ Real.exp (n * Real.log 2 - u ^ 2 / (2 * n)) *
          Real.exp ((u ^ 2 - x₀ ^ 2) / (2 * n)) := mul_le_mul hC hpow (by positivity)
          (Real.exp_pos _).le
      _ = 2 ^ n * Real.exp (-(x₀ ^ 2 / (2 * n ^ 2))) ^ n := by
          rw [← Real.exp_add, ← Real.exp_nat_mul, show (2 : ℝ) ^ n = Real.exp (n * Real.log 2) by
            rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]; simp,
            ← Real.exp_add]
          congr 1; field_simp; ring
      _ ≤ 2 ^ n * Real.cos (α / 2) ^ n := by gcongr
      _ = (2 * Real.cos (α / 2)) ^ n := by rw [mul_pow]

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.binomial_factor_bound__sol := @SymBoolFunc.binomial_factor_bound__sol

-- Prove2me | solution 1 for SymBoolFunc.far_end_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:56.155318+00:00
-- url     : https://prove2.me/submissions/66725ca7-0758-4057-8950-f72ee6114570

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
import Theorems.hex_51.hex_98.Thm_SymBoolFunc_saddle_point_bounds

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

end

section

namespace SymBoolFunc

open Metric Finset

noncomputable def analyticTaylorCoeff (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f 0 / (j.factorial : ℂ)

theorem norm_analyticTaylorCoeff_le_radius {f : ℂ → ℂ} {r A : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hbound : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ A)
    (j : ℕ) : ‖analyticTaylorCoeff f j‖ ≤ A / r ^ j := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hf hbound
  rw [analyticTaylorCoeff, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr
  convert he using 1
  all_goals first | rfl | ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix Finset

variable {K : Type*} [Field K]

/-- Taylor coefficients are the usual derivatives divided by the factorial. -/
theorem taylor_coeff_eq_derivative_div {K : Type*} [Field K] [CharZero K]
    (a : K) (m : ℕ) (P : K[X]) :
    (taylor a P).coeff m = ((derivative^[m]) P).eval a / (m.factorial : K) := by
  have h := congrArg (fun Q : K[X] ↦ Q.eval a)
    (congrFun (factorial_smul_hasseDeriv (R := K) (k := m)) P)
  change (m.factorial • hasseDeriv m P).eval a = ((derivative^[m]) P).eval a at h
  rw [eval_smul, nsmul_eq_mul] at h
  rw [taylor_coeff]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).mpr
  simpa only [mul_comm] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric

theorem polynomial_iteratedDeriv_eval (P : ℂ[X]) (j : ℕ) :
    iteratedDeriv j (fun z ↦ P.eval z) = fun z ↦ ((derivative^[j]) P).eval z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Filter
open scoped Topology

theorem analyticTaylorCoeff_polynomial (P : ℂ[X]) (j : ℕ) :
    analyticTaylorCoeff (fun z ↦ P.eval z) j = P.coeff j := by
  rw [analyticTaylorCoeff, polynomial_iteratedDeriv_eval,
    ← taylor_coeff_eq_derivative_div]
  simp

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

/-- Cauchy's estimate for the coefficients of a polynomial on a circle. -/
theorem norm_coeff_le_of_circle (P : ℂ[X]) {ρ B : ℝ} (hρ : 0 < ρ)
    (h : ∀ z : ℂ, ‖z‖ = ρ → ‖P.eval z‖ ≤ B) (k : ℕ) : ‖P.coeff k‖ ≤ B / ρ ^ k := by
  have hc := norm_analyticTaylorCoeff_le_radius hρ P.differentiable.diffContOnCl
    (fun z hz ↦ h z (by simpa using hz)) k
  rwa [analyticTaylorCoeff_polynomial] at hc

/-- Step 4: summing the test coefficients against the defects beyond `n̄`. -/
theorem far_end_sum_bound__sol {n t nb : ℕ} (ht : 1 ≤ t) (h2t : 2 * t < n) (htnb : t ≤ nb)
    {P : ℂ[X]} {E : ℤ → ℂ} {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hP : ∀ z : ℂ, ‖z‖ = ((t : ℝ) / (n - t))⁻¹ →
      ‖P.eval z‖ ≤ (1 + ((t : ℝ) / (n - t))⁻¹) ^ n * Φ) :
    ‖∑ k ∈ Ico (nb + 1) (n + 1), P.coeff k * E k‖ ≤ (n + 1) * n.choose t * Φ *
      (∑ k ∈ Icc (n - t) n, ((t : ℝ) / (n - t)) ^ (k - (n - t)) * ‖E k‖ +
        ∑ k ∈ Ioo t (n - t), ((t : ℝ) / (n - t))⁻¹ ^ (n - t - k) * ‖E k‖) := by
  set q : ℝ := (t : ℝ) / (n - t) with hq
  have htn : (t : ℝ) < n - t := by
    have : (2 * t : ℝ) < n := by exact_mod_cast h2t
    linarith
  have hq0 : 0 < q := div_pos (by exact_mod_cast ht) (by linarith)
  obtain ⟨-, hsad, -⟩ := saddle_point_bounds ht h2t
  rw [← hq] at hsad
  set B : ℝ := (n + 1) * n.choose t * Φ with hB
  have hB0 : 0 ≤ B := by positivity
  have hcoeff : ∀ k, ‖P.coeff k‖ ≤ B * q⁻¹ ^ (n - t) * q ^ k := by
    intro k
    refine (norm_coeff_le_of_circle P (inv_pos.mpr hq0) hP k).trans ?_
    rw [inv_pow, div_inv_eq_mul, hB]
    calc (1 + q⁻¹) ^ n * Φ * q ^ k ≤ (n + 1) * n.choose t * q⁻¹ ^ (n - t) * Φ * q ^ k := by
          gcongr
      _ = (n + 1) * n.choose t * Φ * q⁻¹ ^ (n - t) * q ^ k := by ring
  have hsplit : ∑ k ∈ Ico (nb + 1) (n + 1), ‖P.coeff k * E k‖ ≤
      ∑ k ∈ Icc (n - t) n, B * (q ^ (k - (n - t)) * ‖E k‖) +
        ∑ k ∈ Ioo t (n - t), B * (q⁻¹ ^ (n - t - k) * ‖E k‖) := by
    have hle : ∀ k ∈ Ico (nb + 1) (n + 1), ‖P.coeff k * E k‖ ≤
        (if n - t ≤ k then B * (q ^ (k - (n - t)) * ‖E k‖) else 0) +
          (if k < n - t then B * (q⁻¹ ^ (n - t - k) * ‖E k‖) else 0) := by
      intro k hk
      rw [norm_mul]
      by_cases hkt : n - t ≤ k
      · rw [ite_eq_left hkt, ite_eq_right (by omega), add_zero]
        have : B * q⁻¹ ^ (n - t) * q ^ k = B * q ^ (k - (n - t)) := by
          rw [show k = (k - (n - t)) + (n - t) by omega, pow_add,
            show k - (n - t) + (n - t) - (n - t) = k - (n - t) by omega, inv_pow]
          field_simp
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hcoeff k).trans this.le) (norm_nonneg _)
      · rw [ite_eq_right hkt, ite_eq_left (by omega), zero_add]
        have : B * q⁻¹ ^ (n - t) * q ^ k = B * q⁻¹ ^ (n - t - k) := by
          rw [show n - t = (n - t - k) + k by omega, pow_add,
            show n - t - k + k - k = n - t - k by omega, inv_pow, inv_pow]
          field_simp
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hcoeff k).trans this.le) (norm_nonneg _)
    refine (sum_le_sum hle).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ by positivity
      simp only [mem_filter, mem_Ico] at hk; simp only [mem_Icc]; omega
    · rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ by positivity
      simp only [mem_filter, mem_Ico] at hk; simp only [mem_Ioo]; omega
  refine (norm_sum_le _ _).trans (hsplit.trans (le_of_eq ?_))
  rw [← mul_sum, ← mul_sum, mul_add]

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.far_end_sum_bound__sol := @SymBoolFunc.far_end_sum_bound__sol

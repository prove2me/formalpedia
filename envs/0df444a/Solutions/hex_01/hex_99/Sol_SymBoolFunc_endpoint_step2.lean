-- Prove2me | solution 1 for SymBoolFunc.endpoint_step2
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:54:37.530386+00:00
-- url     : https://prove2.me/submissions/4055dc09-c4c4-4d11-a89d-a1799655e0c6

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
import Theorems.hex_28.hex_4e.Thm_SymBoolFunc_natDegree_binTransform
import Theorems.hex_43.hex_8d.Thm_SymBoolFunc_norm_annApprox_sub_le
import Theorems.hex_5d.hex_a9.Thm_SymBoolFunc_norm_annCoeff_le
import Theorems.hex_b6.hex_21.Thm_SymBoolFunc_norm_binTransform_endpointTest_le
import Theorems.hex_51.hex_98.Thm_SymBoolFunc_saddle_point_bounds
import Theorems.hex_74.hex_8d.Thm_SymBoolFunc_step2_circle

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

open Polynomial Finset

theorem coeffL1Norm_nonneg (P : ℂ[X]) : 0 ≤ coeffL1Norm P :=
  sum_nonneg (fun _ _ ↦ norm_nonneg _)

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

theorem natDegree_endpointTest_le (m : ℕ) (q u : ℝ) : (endpointTest m q u).natDegree ≤ m := by
  unfold endpointTest
  refine natDegree_comp_le.trans ?_
  have h1 : (C (1 / 2 : ℂ) * (X - C (u : ℂ))).natDegree ≤ 1 := by compute_degree
  have h2 : (geomTailPoly m q).natDegree ≤ m := by
    unfold geomTailPoly
    refine natDegree_sum_le_of_forall_le _ _ fun a ha ↦ ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    refine natDegree_comp_le.trans ?_
    have h3 : (X - 1 : ℂ[X]).natDegree ≤ 1 := by compute_degree
    rw [descPochhammer_natDegree]
    have := Nat.lt_succ_iff.mp (mem_range.mp ha)
    nlinarith
  nlinarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem eval_normRootPoly (u : ℂ) (Z : Multiset ℂ) (x : ℂ) :
    (normRootPoly u Z).eval x = (Z.map fun ζ ↦ (x - ζ) / (u - ζ)).prod := by
  rw [normRootPoly, eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun ζ _ ↦ ?_
  simp [div_eq_inv_mul]

theorem norm_eval_normRootPoly (u : ℂ) (Z : Multiset ℂ) (x : ℂ) :
    ‖(normRootPoly u Z).eval x‖ = (Z.map fun ζ ↦ ‖x - ζ‖ / ‖u - ζ‖).prod := by
  rw [eval_normRootPoly]
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih,
      norm_div]

/-- Upper bound from factor bounds. -/
theorem norm_eval_normRootPoly_le {u : ℂ} {Z : Multiset ℂ} {x : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ζ ∈ Z, ‖x - ζ‖ / ‖u - ζ‖ ≤ c) :
    ‖(normRootPoly u Z).eval x‖ ≤ c ^ Multiset.card Z := by
  rw [norm_eval_normRootPoly]
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (c ^ _) c]
    exact mul_le_mul (h a (Multiset.mem_cons_self a Z))
      (ih fun ζ hζ ↦ h ζ (Multiset.mem_cons_of_mem hζ))
      (Multiset.prod_nonneg fun y hy ↦ by obtain ⟨ζ, -, rfl⟩ := Multiset.mem_map.mp hy; positivity)
      hc

theorem natDegree_normRootPoly_le (u : ℂ) (Z : Multiset ℂ) :
    (normRootPoly u Z).natDegree ≤ Multiset.card Z := by
  rw [normRootPoly]
  refine (natDegree_multiset_prod_le _).trans ?_
  rw [Multiset.map_map]
  calc ((Z.map ((natDegree) ∘ fun ζ ↦ C (u - ζ)⁻¹ * (X - C ζ))).sum)
      ≤ (Z.map fun _ ↦ 1).sum := Multiset.sum_map_le_sum_map _ _ fun ζ _ ↦ by
        simp only [Function.comp_apply]
        exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
    _ = Multiset.card Z := by simp

theorem norm_eval_le_coeffL1Norm_of_le (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖P.eval z‖ ≤ coeffL1Norm P := by
  rw [eval_eq_sum]
  calc
    _ ≤ ∑ j ∈ P.support, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ P.support, ‖P.coeff j‖ := sum_le_sum fun j _ ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    _ = _ := rfl

section Bounds

variable {A : ℂ[X]} {n : ℕ} {u : ℝ} {Z : Multiset ℂ}

theorem eval_annApprox (A : ℂ[X]) (n : ℕ) (u : ℂ) (Z : Multiset ℂ) (NT : ℕ) (x : ℂ) :
    (annApprox A n u Z NT).eval x = (normRootPoly u Z).eval x * ∑ j ∈ range (NT + 1),
      rationalCoeff (annNum A n u) (annDen A n u Z) j * (x - u) ^ j := by
  simp [annApprox, eval_finsetSum]

/-- The bounds on the disk `|x| ≤ 15.5u`: `|Q| ≤ 20^{B_Q}` and
`|G_A| ≤ H_A 60^{B_Q} 34^{N_T+1}`. -/
theorem norm_annApprox_le (hu : 0 < u) (hZ : ∀ ζ ∈ Z, 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖)
    (NT : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 31 / 2 * u)
    (hZ20 : ∀ ζ ∈ Z, ‖x - ζ‖ ≤ 20 * ‖(u : ℂ) - ζ‖) :
    ‖(normRootPoly u Z).eval x‖ ≤ 20 ^ Multiset.card Z ∧
      ‖(annApprox A n u Z NT).eval x‖ ≤
        coeffL1Norm A * 60 ^ Multiset.card Z * 34 ^ (NT + 1) := by
  have hQ : ‖(normRootPoly u Z).eval x‖ ≤ 20 ^ Multiset.card Z := by
    refine norm_eval_normRootPoly_le (by norm_num) fun ζ hζ ↦ ?_
    have hpos : 0 < ‖(u : ℂ) - ζ‖ := lt_of_lt_of_le (by positivity) (hZ ζ hζ)
    rw [div_le_iff₀ hpos]; exact hZ20 ζ hζ
  refine ⟨hQ, ?_⟩
  have hxu : ‖x - u‖ ≤ 33 / 2 * u := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]; linarith)
  set B : ℝ := coeffL1Norm A * 3 ^ Multiset.card Z with hB
  have hB0 : 0 ≤ B := by positivity [coeffL1Norm_nonneg A]
  have hS : ‖∑ j ∈ range (NT + 1), rationalCoeff (annNum A n u) (annDen A n u Z) j *
      (x - u) ^ j‖ ≤ B * ∑ j ∈ range (NT + 1), (33 : ℝ) ^ j := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_pow]
    have h1 := norm_annCoeff_le (A := A) (n := n) hu hZ j
    have h2 : ‖x - u‖ ^ j ≤ (33 / 2 * u) ^ j := pow_le_pow_left₀ (norm_nonneg _) hxu j
    calc _ ≤ B * (2 / u) ^ j * (33 / 2 * u) ^ j := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = B * 33 ^ j := by rw [mul_assoc, ← mul_pow]; congr 2; field_simp
  have hgeom : ∑ j ∈ range (NT + 1), (33 : ℝ) ^ j ≤ 34 ^ (NT + 1) := by
    rw [geom_sum_eq (by norm_num)]
    have : (33 : ℝ) ^ (NT + 1) ≤ 34 ^ (NT + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h0 : (0 : ℝ) ≤ 33 ^ (NT + 1) := by positivity
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  rw [eval_annApprox, norm_mul]
  calc ‖(normRootPoly u Z).eval x‖ * ‖∑ j ∈ range (NT + 1),
        rationalCoeff (annNum A n u) (annDen A n u Z) j * (x - u) ^ j‖
      ≤ 20 ^ Multiset.card Z * (B * 34 ^ (NT + 1)) :=
        mul_le_mul hQ (hS.trans (mul_le_mul_of_nonneg_left hgeom hB0)) (norm_nonneg _)
          (by positivity)
    _ = coeffL1Norm A * 60 ^ Multiset.card Z * 34 ^ (NT + 1) := by
        rw [hB, show (60 : ℝ) = 20 * 3 by norm_num, mul_pow]; ring

theorem natDegree_annApprox_le (A : ℂ[X]) (n : ℕ) (u : ℂ) (Z : Multiset ℂ) (NT : ℕ) :
    (annApprox A n u Z NT).natDegree ≤ Multiset.card Z + NT := by
  rw [annApprox]
  refine natDegree_mul_le.trans (add_le_add (natDegree_normRootPoly_le u Z) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_pow_le.trans ?_
  have := natDegree_X_sub_C_le (R := ℂ) u
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  nlinarith

end Bounds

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

/-- Step 2: summing the comparison coefficients against the defects. -/
theorem comparison_sum_bound {n t nb : ℕ} (ht : 1 ≤ t) (h2t : 2 * t < n) (htnb : t ≤ nb)
    {P : ℂ[X]} {E : ℤ → ℂ} {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hP : ∀ z : ℂ, ‖z‖ = (t : ℝ) / (n - t) →
      ‖P.eval z‖ ≤ (1 + (t : ℝ) / (n - t)) ^ n * Φ) :
    ‖∑ k ∈ range (nb + 1), P.coeff k * E k‖ ≤ (n + 1) * n.choose t * Φ *
      (∑ k ∈ range (t + 1), ((t : ℝ) / (n - t)) ^ (t - k) * ‖E k‖ +
        ∑ k ∈ Ioc t nb, ((t : ℝ) / (n - t))⁻¹ ^ (k - t) * ‖E k‖) := by
  set q : ℝ := (t : ℝ) / (n - t) with hq
  have htn : (t : ℝ) < n - t := by
    have : (2 * t : ℝ) < n := by exact_mod_cast h2t
    linarith
  have hq0 : 0 < q := div_pos (by exact_mod_cast ht) (by linarith)
  obtain ⟨hsad, -⟩ := saddle_point_bounds ht h2t
  rw [← hq] at hsad
  set B : ℝ := (n + 1) * n.choose t * Φ with hB
  have hB0 : 0 ≤ B := by positivity
  have hcoeff : ∀ k, ‖P.coeff k‖ ≤ B * q ^ t / q ^ k := by
    intro k
    refine (norm_coeff_le_of_circle P hq0 hP k).trans ?_
    rw [div_le_div_iff_of_pos_right (by positivity), hB]
    calc (1 + q) ^ n * Φ ≤ (n + 1) * n.choose t * q ^ t * Φ :=
          mul_le_mul_of_nonneg_right hsad hΦ
      _ = (n + 1) * n.choose t * Φ * q ^ t := by ring
  rw [← sum_range_add_sum_Ico _ (show t + 1 ≤ nb + 1 by omega), mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
    have hk : k ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [norm_mul]
    have : B * q ^ t / q ^ k = B * q ^ (t - k) := by
      rw [show t = (t - k) + k by omega, pow_add, show t - k + k - k = t - k by omega]
      field_simp
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hcoeff k).trans this.le) (norm_nonneg _)
  · rw [show Ico (t + 1) (nb + 1) = Ioc t nb by ext; simp only [mem_Ico, mem_Ioc]; omega,
      mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
    have hk : t < k := (mem_Ioc.mp hk).1
    rw [norm_mul]
    have : B * q ^ t / q ^ k = B * q⁻¹ ^ (k - t) := by
      rw [show k = (k - t) + t by omega, pow_add, show k - t + t - t = k - t by omega, inv_pow]
      field_simp
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hcoeff k).trans this.le) (norm_nonneg _)

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

/-- Step 2 of Theorem `thm:endpoint-comparison`: the comparison term. -/
theorem endpoint_step2__sol (F : FilterData C W η) (A : ShortAnnihilator C) {m : ℕ} (hm1 : 1 ≤ m)
    (ht1 : 1 ≤ W.t) (hnb : W.t ≤ n / 2) (hu128 : ((n - 2 * W.t : ℕ) : ℝ) ≤ n / 128)
    (hu1 : 1 ≤ n - 2 * W.t)
    (hmn : (m : ℝ) * (n + 1) ≤ 2 * ((n - 2 * W.t : ℕ) : ℝ) ^ 2) {Z : Multiset ℂ}
    (hZ1 : ∀ ζ ∈ Z, 7 / 8 * ((n - 2 * W.t : ℕ) : ℝ) ≤ ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖)
    (hZ20 : ∀ ζ ∈ Z, ∀ x : ℂ, ‖x‖ ≤ 31 / 2 * ((n - 2 * W.t : ℕ) : ℝ) →
      ‖x - ζ‖ ≤ 20 * ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖)
    {fA : ℂ[X]} (hfA : binTransform n fA =
      annApprox A.Ac n ((n - 2 * W.t : ℕ) : ℝ) Z (16 * m) *
        binTransform n (endpointTest m W.qt ((n - 2 * W.t : ℕ) : ℝ)))
    (hD : ((Multiset.card Z + 16 * m + m : ℕ) : ℝ) ≤
      (15 * ((n - 2 * W.t : ℕ) : ℝ)) ^ 2 / (2 * n))
    {ς : ℝ} (hς0 : 0 ≤ ς) (hς : ς ≤ ((n - 2 * W.t : ℕ) : ℝ) / 8) :
    ‖∑ k ∈ range (n / 2 + 1), (A.Ac * testGF n (endpointTest m W.qt ((n - 2 * W.t : ℕ) : ℝ)) -
        testGF n fA).coeff k * F.E k‖ ≤
      (n + 1) * n.choose W.t *
        (2 * coeffL1Norm A.Ac * 9 ^ Multiset.card Z *
            (2 * ς / ((n - 2 * W.t : ℕ) : ℝ)) ^ (16 * m + 1) *
            endVH m W.qt ((n - 2 * W.t : ℕ) : ℝ) +
          2 * (coeffL1Norm A.Ac * 60 ^ Multiset.card Z * 34 ^ (16 * m + 1) *
            endVH m W.qt ((n - 2 * W.t : ℕ) : ℝ)) *
          (Real.exp (-(ς ^ 2 / (4 * n))) +
            Real.exp (-(50 * n * (((n - 2 * W.t : ℕ) : ℝ) / n) ^ 2)))) *
      (∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖F.E k‖ +
        ∑ k ∈ Ioc W.t (n / 2), W.qt⁻¹ ^ (k - W.t) * ‖F.E k‖) := by
  have h2t := W.two_t_lt
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := ((n - 2 * W.t : ℕ) : ℝ) with hu
  have hu0 : (1 : ℝ) ≤ u := by rw [hu]; exact_mod_cast hu1
  have htn : (W.t : ℝ) < n - W.t := by
    have : (2 * W.t : ℝ) < n := by exact_mod_cast h2t
    linarith
  have hq0 : 0 < W.qt := div_pos (by exact_mod_cast ht1) (by linarith)
  have hq1 : W.qt < 1 := (div_lt_one (by linarith)).mpr htn
  set f := endpointTest m W.qt u with hf
  set H := binTransform n f with hH
  set G := annApprox A.Ac n u Z (16 * m) with hG
  set HA := coeffL1Norm A.Ac with hHA
  have hHA0 : 0 ≤ HA := coeffL1Norm_nonneg _
  set VH := endVH m W.qt u with hVH
  have hHb : ∀ x : ℂ, ‖x‖ ≤ 16 * u → ‖H.eval x‖ ≤ VH := fun x hx ↦
    norm_binTransform_endpointTest_le hm1 hq0 hq1 h2t hu0 hmn (by linarith) hx
  have hVH0 : 0 ≤ VH := (norm_nonneg _).trans (hHb 0 (by simp; linarith))
  set M0 := HA * 60 ^ Multiset.card Z * 34 ^ (16 * m + 1) * VH with hM0
  have hupos : 0 < u := by linarith
  have hGH : ∀ x : ℂ, ‖x‖ ≤ 15 * u → ‖(G * H).eval x‖ ≤ M0 := by
    intro x hx
    rw [eval_mul, norm_mul, hM0]
    exact mul_le_mul (norm_annApprox_le hupos hZ1 (16 * m) (by linarith)
      (fun ζ hζ ↦ hZ20 ζ hζ x (by linarith))).2 (hHb x (by linarith)) (norm_nonneg _)
      (by positivity)
  have hM0' : HA * VH ≤ M0 := by
    rw [hM0]
    have h1 : (1 : ℝ) ≤ 60 ^ Multiset.card Z * 34 ^ (16 * m + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    nlinarith [mul_nonneg hHA0 hVH0]
  have hTay : ∀ x : ℂ, ‖x - u‖ ≤ ς → ‖A.Ac.eval (lamCoord n x) - G.eval x‖ ≤
      2 * HA * 9 ^ Multiset.card Z * (2 * ς / u) ^ (16 * m + 1) := fun x hx ↦
    norm_annApprox_sub_le hupos hZ1 (16 * m) (by linarith) hx
  have hdH : H.natDegree ≤ Multiset.card Z + 16 * m + m := by
    rw [hH, natDegree_binTransform hn ((natDegree_endpointTest_le _ _ _).trans (by
      have : (m : ℝ) ≤ n := by nlinarith
      exact_mod_cast this))]
    exact (natDegree_endpointTest_le _ _ _).trans (by omega)
  have hdGH : (G * H).natDegree ≤ Multiset.card Z + 16 * m + m := by
    refine natDegree_mul_le.trans ?_
    have h1 : G.natDegree ≤ Multiset.card Z + 16 * m := natDegree_annApprox_le A.Ac n u Z (16 * m)
    have h2 : H.natDegree ≤ m := by
      rw [hH, natDegree_binTransform hn ((natDegree_endpointTest_le _ _ _).trans (by
        have : (m : ℝ) ≤ n := by nlinarith
        exact_mod_cast this))]
      exact natDegree_endpointTest_le _ _ _
    omega
  have hcirc := step2_circle ht1 h2t hu128 (A := A.Ac) (H := H) (G := G) (f := f) (fA := fA)
    rfl hfA (fun z hz ↦ norm_eval_le_coeffL1Norm_of_le _ hz) hHA0 hHb hGH hM0' hTay hς0 hς
    hdH hdGH hD hu1
  have hΦ : 0 ≤ 2 * HA * 9 ^ Multiset.card Z * (2 * ς / u) ^ (16 * m + 1) * VH +
      2 * M0 * (Real.exp (-(ς ^ 2 / (4 * n))) + Real.exp (-(50 * n * (u / n) ^ 2))) := by
    positivity
  exact comparison_sum_bound ht1 h2t hnb hΦ hcirc

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.endpoint_step2__sol := @SymBoolFunc.endpoint_step2__sol

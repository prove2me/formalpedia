-- Prove2me | solution 1 for SymBoolFunc.norm_annApprox_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:59.896913+00:00
-- url     : https://prove2.me/submissions/0c7ce634-ba0a-4720-94bb-5c588d38dfa4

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
import Theorems.hex_5d.hex_a9.Thm_SymBoolFunc_norm_annCoeff_le

section

namespace SymBoolFunc

open Metric Finset

noncomputable def analyticTaylorCoeff (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f 0 / (j.factorial : ℂ)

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

theorem analyticTaylorCoeff_congr {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 0] g) (j : ℕ) :
    analyticTaylorCoeff f j = analyticTaylorCoeff g j := by
  rw [analyticTaylorCoeff, analyticTaylorCoeff, hfg.iteratedDeriv_eq]

theorem analyticTaylorCoeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    analyticTaylorCoeff (fun z ↦ f z * g z) j =
      ∑ i ∈ range (j + 1), analyticTaylorCoeff f i * analyticTaylorCoeff g (j - i) := by
  rw [analyticTaylorCoeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, sum_div]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.cast_choose ℂ hij, analyticTaylorCoeff, analyticTaylorCoeff]
  have hfac (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem rationalCoeff_convolution (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), D.coeff i * rationalCoeff N D (m - i) = N.coeff m := by
  have hD' : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have h : (D : PowerSeries ℂ) * ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹) = N := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hD', mul_one]
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at this
  simpa [rationalCoeff, Polynomial.coeff_coe] using this

/-- Two sequences with the same convolution against `D`, `D(0) ≠ 0`, are equal. -/
theorem eq_of_convolution_eq (D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (a b : ℕ → ℂ)
    (h : ∀ m, ∑ i ∈ range (m + 1), D.coeff i * a (m - i) =
      ∑ i ∈ range (m + 1), D.coeff i * b (m - i)) : a = b := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h m
    rw [sum_range_succ', sum_range_succ'] at hm
    have hrest : ∑ i ∈ range m, D.coeff (i + 1) * a (m - (i + 1)) =
        ∑ i ∈ range m, D.coeff (i + 1) * b (m - (i + 1)) := by
      apply sum_congr rfl; intro i hi
      rw [ih (m - (i + 1)) (by have := mem_range.mp hi; omega)]
    rw [hrest, Nat.sub_zero] at hm
    have := add_left_cancel hm
    exact mul_left_cancel₀ hD this

theorem rationalCoeff_eq_analyticTaylorCoeff (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (j : ℕ) :
    rationalCoeff N D j = analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z) j := by
  have hD0 : D.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
  have hfan : AnalyticAt ℂ (fun z ↦ N.eval z / D.eval z) 0 :=
    (N.differentiable.analyticAt 0).div (D.differentiable.analyticAt 0) hD0
  have hconv : ∀ m, ∑ i ∈ range (m + 1), D.coeff i *
      analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z) (m - i) = N.coeff m := by
    intro m
    have hev : (fun z ↦ D.eval z * (N.eval z / D.eval z)) =ᶠ[nhds 0] fun z ↦ N.eval z := by
      have hc : ContinuousAt (fun z ↦ D.eval z) 0 := D.continuous.continuousAt
      filter_upwards [hc.eventually_ne hD0] with z hz
      field_simp
    have := analyticTaylorCoeff_mul (D.differentiable.analyticAt 0) hfan m
    rw [analyticTaylorCoeff_congr hev, analyticTaylorCoeff_polynomial] at this
    rw [this]
    apply sum_congr rfl; intro i _
    rw [analyticTaylorCoeff_polynomial]
  have := eq_of_convolution_eq D hD (rationalCoeff N D)
    (analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z))
    (fun m ↦ by rw [rationalCoeff_convolution N D hD m, hconv m])
  exact congrFun this j

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped Real Interval

theorem hasSum_rationalCoeff {N D : ℂ[X]} {R : ℝ} (hD : ∀ z : ℂ, ‖z‖ < R → D.eval z ≠ 0)
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun j ↦ rationalCoeff N D j * z ^ j) (N.eval z / D.eval z) := by
  have hR : 0 < R := (norm_nonneg z).trans_lt hz
  have hD0 : D.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]; exact hD 0 (by simpa using hR)
  have hd : DifferentiableOn ℂ (fun w ↦ N.eval w / D.eval w) (Metric.ball 0 R) := fun w hw ↦
    ((N.differentiable w).div (D.differentiable w)
      (hD w (mem_ball_zero_iff.mp hw))).differentiableWithinAt
  have := Complex.hasSum_taylorSeries_on_ball hd (mem_ball_zero_iff.mpr hz)
  convert this using 1 <;> try with_reducible_and_instances rfl
  funext j
  rw [rationalCoeff_eq_analyticTaylorCoeff N D hD0]
  simp only [analyticTaylorCoeff, sub_zero, smul_eq_mul]
  ring

open scoped ComplexConjugate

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

/-- Lower bound from factor bounds. -/
theorem le_norm_eval_normRootPoly {u : ℂ} {Z : Multiset ℂ} {x : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ζ ∈ Z, c ≤ ‖x - ζ‖ / ‖u - ζ‖) :
    c ^ Multiset.card Z ≤ ‖(normRootPoly u Z).eval x‖ := by
  rw [norm_eval_normRootPoly]
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (c ^ _) c]
    exact mul_le_mul (h a (Multiset.mem_cons_self a Z))
      (ih fun ζ hζ ↦ h ζ (Multiset.mem_cons_of_mem hζ)) (pow_nonneg hc _)
      (hc.trans (h a (Multiset.mem_cons_self a Z)))

theorem eval_lamPoly (A : ℂ[X]) (n : ℕ) {x : ℂ} (hx : x + n ≠ 0) :
    (lamPoly A n).eval x = A.eval (lamCoord n x) * (x + n) ^ A.natDegree := by
  rw [lamPoly, eval_finsetSum, eval_eq_sum_range, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ A.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, lamCoord]
  rw [div_pow, show A.natDegree = i + (A.natDegree - i) by omega, pow_add]
  rw [show i + (A.natDegree - i) - i = A.natDegree - i by omega]
  field_simp

theorem eval_annNum_div_annDen {A : ℂ[X]} {n : ℕ} {u : ℂ} {Z : Multiset ℂ} {w : ℂ}
    (hn : u + w + n ≠ 0) (hQ : (normRootPoly u Z).eval (u + w) ≠ 0) :
    (annNum A n u).eval w / (annDen A n u Z).eval w =
      A.eval (lamCoord n (u + w)) / (normRootPoly u Z).eval (u + w) := by
  simp only [annNum, annDen, eval_comp, eval_add, eval_X, eval_C, eval_mul, eval_pow]
  rw [add_comm w u, eval_lamPoly A n hn]
  have : (u + w + n) ^ A.natDegree ≠ 0 := pow_ne_zero _ hn
  field_simp

section Bounds

variable {A : ℂ[X]} {n : ℕ} {u : ℝ} {Z : Multiset ℂ}

theorem factor_lower {ζ w : ℂ} {u : ℝ} (hu : 0 < u) (hζ : 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖) :
    1 - ‖w‖ / (7 / 8 * u) ≤ ‖(u : ℂ) + w - ζ‖ / ‖(u : ℂ) - ζ‖ := by
  have hpos : 0 < ‖(u : ℂ) - ζ‖ := lt_of_lt_of_le (by positivity) hζ
  have h1 : ‖(u : ℂ) - ζ‖ - ‖w‖ ≤ ‖(u : ℂ) + w - ζ‖ := by
    have := norm_sub_norm_le ((u : ℂ) - ζ) (-w)
    rw [sub_neg_eq_add, norm_neg, show (u : ℂ) - ζ + w = u + w - ζ by ring] at this
    linarith
  have h2 : ‖w‖ / ‖(u : ℂ) - ζ‖ ≤ ‖w‖ / (7 / 8 * u) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hζ
  rw [le_div_iff₀ hpos]
  have : ‖w‖ / ‖(u : ℂ) - ζ‖ * ‖(u : ℂ) - ζ‖ = ‖w‖ := div_mul_cancel₀ _ hpos.ne'
  nlinarith

theorem factor_upper {ζ w : ℂ} {u : ℝ} (hu : 0 < u) (hζ : 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖) :
    ‖(u : ℂ) + w - ζ‖ / ‖(u : ℂ) - ζ‖ ≤ 1 + ‖w‖ / (7 / 8 * u) := by
  have hpos : 0 < ‖(u : ℂ) - ζ‖ := lt_of_lt_of_le (by positivity) hζ
  have h1 : ‖(u : ℂ) + w - ζ‖ ≤ ‖(u : ℂ) - ζ‖ + ‖w‖ := by
    rw [show (u : ℂ) + w - ζ = (u - ζ) + w by ring]; exact norm_add_le _ _
  have h2 : ‖w‖ / ‖(u : ℂ) - ζ‖ ≤ ‖w‖ / (7 / 8 * u) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hζ
  rw [div_le_iff₀ hpos]
  have : ‖w‖ / ‖(u : ℂ) - ζ‖ * ‖(u : ℂ) - ζ‖ = ‖w‖ := div_mul_cancel₀ _ hpos.ne'
  nlinarith

theorem annDen_eval_ne (hu : 0 < u) (hZ : ∀ ζ ∈ Z, 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖) {w : ℂ}
    (hw : ‖w‖ < 7 / 8 * u) : (annDen A n u Z).eval w ≠ 0 := by
  have hn : (u : ℂ) + w + n ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at this
    have := Complex.abs_re_le_norm w
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [abs_le.mp ‹|w.re| ≤ ‖w‖›]
  have hQ : (normRootPoly u Z).eval (u + w) ≠ 0 := by
    have hc : 0 < 1 - ‖w‖ / (7 / 8 * u) := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hw
    have := le_norm_eval_normRootPoly hc.le (fun ζ hζ ↦ factor_lower (w := w) hu (hZ ζ hζ))
    exact norm_pos_iff.mp (lt_of_lt_of_le (pow_pos hc _) this)
  simp only [annDen, eval_comp, eval_mul, eval_pow, eval_add, eval_X, eval_C]
  rw [add_comm w u]
  exact mul_ne_zero (pow_ne_zero _ hn) hQ

theorem eval_annApprox (A : ℂ[X]) (n : ℕ) (u : ℂ) (Z : Multiset ℂ) (NT : ℕ) (x : ℂ) :
    (annApprox A n u Z NT).eval x = (normRootPoly u Z).eval x * ∑ j ∈ range (NT + 1),
      rationalCoeff (annNum A n u) (annDen A n u Z) j * (x - u) ^ j := by
  simp [annApprox, eval_finsetSum]

/-- The Taylor remainder: `|A(λ(x)) - G_A(x)| ≤ 2 H_A 9^{B_Q} (2ς/u)^{N_T+1}` for
`|x - u| ≤ ς ≤ u/4`. -/
theorem norm_annApprox_sub_le__sol (hu : 0 < u) (hZ : ∀ ζ ∈ Z, 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖)
    (NT : ℕ) {ς : ℝ} (hς : ς ≤ u / 4) {x : ℂ} (hx : ‖x - u‖ ≤ ς) :
    ‖A.eval (lamCoord n x) - (annApprox A n u Z NT).eval x‖ ≤
      2 * coeffL1Norm A * 9 ^ Multiset.card Z * (2 * ς / u) ^ (NT + 1) := by
  set w := x - u with hw
  have hxw : (u : ℂ) + w = x := by rw [hw]; ring
  have hς0 : 0 ≤ ς := (norm_nonneg _).trans hx
  have hwR : ‖w‖ < 7 / 8 * u := by linarith
  set g : ℕ → ℂ := fun j ↦ rationalCoeff (annNum A n u) (annDen A n u Z) j with hg
  have hsum := hasSum_rationalCoeff (N := annNum A n u) (D := annDen A n u Z) (R := 7 / 8 * u)
    (fun z hz ↦ annDen_eval_ne hu hZ hz) hwR
  have hn : (u : ℂ) + w + n ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at this
    have := abs_le.mp (Complex.abs_re_le_norm w)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hQup : ‖(normRootPoly u Z).eval x‖ ≤ 3 ^ Multiset.card Z := by
    refine norm_eval_normRootPoly_le (by norm_num) fun ζ hζ ↦ ?_
    have := factor_upper (w := w) hu (hZ ζ hζ)
    rw [hxw] at this
    have h2 : ‖w‖ / (7 / 8 * u) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hQ : (normRootPoly u Z).eval x ≠ 0 := by
    have hc : 0 < 1 - ‖w‖ / (7 / 8 * u) := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hwR
    have := le_norm_eval_normRootPoly hc.le (fun ζ hζ ↦ factor_lower (w := w) hu (hZ ζ hζ))
    rw [hxw] at this
    exact norm_pos_iff.mp (lt_of_lt_of_le (pow_pos hc _) this)
  rw [eval_annNum_div_annDen hn (by rwa [hxw]), hxw] at hsum
  -- the tail of the Taylor series
  have htail := (hasSum_nat_add_iff' (NT + 1)).mpr hsum
  set r : ℝ := 2 * ς / u with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by rw [hr, div_le_iff₀ hu]; linarith
  set B : ℝ := coeffL1Norm A * 3 ^ Multiset.card Z with hB
  have hB0 : 0 ≤ B := by positivity [coeffL1Norm_nonneg A]
  have hmaj : HasSum (fun j : ℕ ↦ B * r ^ (NT + 1) * r ^ j) (B * r ^ (NT + 1) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have hterm : ∀ j : ℕ, ‖g (j + (NT + 1)) * w ^ (j + (NT + 1))‖ ≤ B * r ^ (NT + 1) * r ^ j := by
    intro j
    rw [norm_mul, norm_pow]
    have h1 := norm_annCoeff_le (A := A) (n := n) hu hZ (j + (NT + 1))
    have h2 : ‖w‖ ^ (j + (NT + 1)) ≤ ς ^ (j + (NT + 1)) := pow_le_pow_left₀ (norm_nonneg _) hx _
    calc ‖g (j + (NT + 1))‖ * ‖w‖ ^ (j + (NT + 1))
        ≤ B * (2 / u) ^ (j + (NT + 1)) * ς ^ (j + (NT + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = B * r ^ (NT + 1) * r ^ j := by
          rw [hr, mul_assoc, ← mul_pow, show 2 / u * ς = 2 * ς / u by ring, pow_add]; ring
  have htail_le := tsum_of_norm_bounded hmaj hterm
  rw [htail.tsum_eq] at htail_le
  have hdiff : A.eval (lamCoord n x) - (annApprox A n u Z NT).eval x =
      (normRootPoly u Z).eval x * (A.eval (lamCoord n x) / (normRootPoly u Z).eval x -
        ∑ j ∈ range (NT + 1), g j * w ^ j) := by
    rw [eval_annApprox, mul_sub, mul_div_cancel₀ _ hQ]
  rw [hdiff, norm_mul]
  have h1r : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖(normRootPoly u Z).eval x‖ * ‖A.eval (lamCoord n x) / (normRootPoly u Z).eval x -
        ∑ j ∈ range (NT + 1), g j * w ^ j‖
      ≤ 3 ^ Multiset.card Z * (B * r ^ (NT + 1) * (1 - r)⁻¹) :=
        mul_le_mul hQup htail_le (norm_nonneg _) (by positivity)
    _ ≤ 3 ^ Multiset.card Z * (B * r ^ (NT + 1) * 2) := by gcongr
    _ = 2 * coeffL1Norm A * 9 ^ Multiset.card Z * r ^ (NT + 1) := by
        rw [hB, show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]; ring

end Bounds

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.norm_annApprox_sub_le__sol := @SymBoolFunc.norm_annApprox_sub_le__sol

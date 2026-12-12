-- Prove2me | solution 1 for SymBoolFunc.prediction_left
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:58.051999+00:00
-- url     : https://prove2.me/submissions/61782db1-a757-4e4f-ab20-3daf5f1c3764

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
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction

section

theorem Multiset.norm_prod_map {α β : Type*} [SeminormedCommRing α] [NormOneClass α] [NormMulClass α] (s : Multiset β) (f : β → α) :
    ‖(s.map f).prod‖ = (s.map (‖f ·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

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

open MeasureTheory Polynomial
open scoped ComplexConjugate

theorem unitCircleParam_pow (k : ℕ) (t : AddCircle (1 : ℝ)) :
    unitCircleParam t ^ k = fourier (k : ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, fourier_add]
    rfl

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric Finset

theorem exists_predictor_cauchy_radius {δ : ℝ} (hδ : 0 < δ) {j : ℕ} (hj : 0 < j) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Real.exp (δ * r / (1 - r)) / r ^ j ≤ Real.exp (2 * Real.sqrt (δ * j)) := by
  have hjR : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  let t := Real.sqrt (δ / j)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = δ / j := Real.sq_sqrt (by positivity)
  have hδt : δ = (j : ℝ) * t ^ 2 := by
    rw [ht2, mul_div_cancel₀ _ hjR.ne']
  have hsqrt : Real.sqrt (δ * j) = (j : ℝ) * t := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), hδt]
    ring
  let r := 1 / (1 + t)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by dsimp only [r]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have hexponent : δ * r / (1 - r) = (j : ℝ) * t := by
    dsimp only [r]
    rw [hδt]
    field_simp [ht.ne']
    ring
  have hinv : 1 / r = 1 + t := by dsimp only [r]; simp
  refine ⟨r, hr, hr1, ?_⟩
  rw [hexponent, hsqrt, div_eq_mul_inv, ← one_div, ← one_div_pow, hinv]
  calc
    _ ≤ Real.exp ((j : ℝ) * t) * Real.exp t ^ j := by
      apply mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp t]
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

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

open Metric MeasureTheory

theorem exists_larger_analytic_disk {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    ∃ r : ℝ, 1 < r ∧ AnalyticOnNhd ℂ f (closedBall 0 r) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) hf
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  exact ⟨δ + 1, by linarith, hsub⟩

theorem summable_norm_analyticTaylorCoeff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Summable (fun n ↦ ‖analyticTaylorCoeff f n‖) := by
  obtain ⟨r, hr, hfr⟩ := exists_larger_analytic_disk hf
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hfr.continuousOn.mono sphere_subset_closedBall)
  have hs : Summable (fun n : ℕ ↦ A * (r⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)).mul_left A
  apply hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  simpa only [div_eq_mul_inv, inv_pow] using norm_analyticTaylorCoeff_le_radius
    (zero_lt_one.trans hr)
    ((hfr.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl) hA n

theorem hasSum_analytic_circle_series {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun n : ℕ ↦ analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) (analyticCircleMap f hf) := by
  have hs : Summable (fun n : ℕ ↦ analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) := by
    apply Summable.of_norm
    simpa only [norm_smul, fourier_norm, mul_one] using summable_norm_analyticTaylorCoeff hf
  have he : (∑' n : ℕ, analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) = analyticCircleMap f hf := by
    ext t
    apply ((ContinuousMap.evalCLM ℂ t).hasSum hs.hasSum).unique
    obtain ⟨r, hr, hfr⟩ := exists_larger_analytic_disk hf
    have ht : unitCircleParam t ∈ ball (0 : ℂ) r := by
      simpa only [mem_ball, dist_zero_right, norm_unitCircleParam] using hr
    convert Complex.hasSum_taylorSeries_on_ball
      (hfr.differentiableOn.mono ball_subset_closedBall) ht using 1 <;> try with_reducible_and_instances rfl
    · ext n
      simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        ← unitCircleParam_pow, analyticTaylorCoeff, sub_zero, smul_eq_mul]
      ring
    · rfl
  exact he ▸ hs.hasSum

noncomputable def circleFourierCoeffCLM (k : ℤ) : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).comp
    (fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ))

theorem circleFourierCoeffCLM_apply (k : ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    circleFourierCoeffCLM k f = fourierCoeff f k := by
  change fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f) k = _
  rw [fourierBasis_repr, fourierCoeff_toLp]

theorem fourierCoeff_analyticCircleMap_nat {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (k : ℕ) :
    fourierCoeff (analyticCircleMap f hf) (k : ℤ) = analyticTaylorCoeff f k := by
  have hs := (circleFourierCoeffCLM k).hasSum (hasSum_analytic_circle_series hf)
  simp only [map_smul, circleFourierCoeffCLM_apply,
    fourierCoeff_fourier] at hs
  have he : (fun n : ℕ ↦ analyticTaylorCoeff f n •
      (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) (k : ℤ)) =
      (Pi.single k (analyticTaylorCoeff f k) : ℕ → ℂ) := by
    funext n
    by_cases hn : n = k
    · subst n
      simp
    · simp [hn, Ne.symm hn]
  rw [he] at hs
  apply hs.unique
  simpa only [Pi.single_eq_same] using
    (hasSum_single (f := (Pi.single k (analyticTaylorCoeff f k) : ℕ → ℂ)) k
      (fun n hn ↦ by simp [hn]))

theorem fourierCoeff_analyticCircleMap_neg {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {k : ℤ} (hk : k < 0) :
    fourierCoeff (analyticCircleMap f hf) k = 0 := by
  have hs := (circleFourierCoeffCLM k).hasSum (hasSum_analytic_circle_series hf)
  simp only [map_smul, circleFourierCoeffCLM_apply,
    fourierCoeff_fourier] at hs
  have he : (fun n : ℕ ↦ analyticTaylorCoeff f n •
      (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k) = 0 := by
    funext n
    have hnk : k ≠ (n : ℤ) := ne_of_lt (hk.trans_le (Int.natCast_nonneg n))
    simp [hnk]
  rw [he] at hs
  exact hs.unique hasSum_zero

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

/-- Unit-circle evaluations cost no more than the coefficient norm. -/
theorem norm_eval_le_coeffL1Norm (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖P.eval z‖ ≤ coeffL1Norm P := by
  rw [eval_eq_sum]
  calc
    _ ≤ ∑ j ∈ P.support, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, norm_pow, hz, one_pow, mul_one]; rfl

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

noncomputable def analyticTaylorPolynomial (f : ℂ → ℂ) (ℓ : ℕ) : ℂ[X] := by
  classical
  exact Polynomial.ofFn ℓ (fun j ↦ analyticTaylorCoeff f j.val)

theorem analyticTaylorPolynomial_degree_lt (f : ℂ → ℂ) (ℓ : ℕ) :
    (analyticTaylorPolynomial f ℓ).degree < ℓ := by
  classical
  exact ofFn_degree_lt _

theorem analyticTaylorPolynomial_coeff {f : ℂ → ℂ} {ℓ j : ℕ} (hj : j < ℓ) :
    (analyticTaylorPolynomial f ℓ).coeff j = analyticTaylorCoeff f j := by
  classical
  exact ofFn_coeff_eq_val_of_lt _ hj

theorem mul_analyticTaylorPolynomial_coeff (P : ℂ[X]) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) {ℓ j : ℕ} (hj : j < ℓ) :
    (P * analyticTaylorPolynomial f ℓ).coeff j =
      analyticTaylorCoeff (fun z ↦ P.eval z * f z) j := by
  rw [analyticTaylorCoeff_mul (P.differentiable.analyticAt 0) hf, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  rw [analyticTaylorCoeff_polynomial,
    analyticTaylorPolynomial_coeff (Nat.lt_of_le_of_lt (Nat.sub_le j i) hj)]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric MeasureTheory Polynomial Finset
open scoped ComplexConjugate

theorem hasSum_circle_inner (f g : C(AddCircle (1 : ℝ), ℂ)) :
    HasSum (fun k : ℤ ↦ fourierCoeff g k * conj (fourierCoeff f k))
      (∫ t, g t * conj (f t) ∂AddCircle.haarAddCircle) := by
  have hs := lp.hasSum_inner (𝕜 := ℂ)
    (fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f))
    (fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g))
  simpa only [fourierBasis.repr.inner_map_map, fourierBasis_repr, fourierCoeff_toLp,
    RCLike.inner_apply, ContinuousMap.inner_toLp] using hs

theorem hasSum_analytic_circle_inner {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ analyticTaylorCoeff g k * conj (analyticTaylorCoeff f k))
      (∫ t, g (unitCircleParam t) * conj (f (unitCircleParam t))
        ∂AddCircle.haarAddCircle) := by
  have hs := hasSum_circle_inner (analyticCircleMap f hf) (analyticCircleMap g hg)
  have hzero (k : ℤ) (hk : k ∉ Set.range (Nat.cast : ℕ → ℤ)) :
      fourierCoeff (analyticCircleMap g hg) k *
        conj (fourierCoeff (analyticCircleMap f hf) k) = 0 := by
    have hk0 : k < 0 := by
      by_contra h
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
      exact hk ⟨n, rfl⟩
    rw [fourierCoeff_analyticCircleMap_neg hg hk0, zero_mul]
  have hn := ((Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)).hasSum_iff
    hzero).mpr hs
  simp only [Function.comp_def, fourierCoeff_analyticCircleMap_nat] at hn
  simpa only [analyticCircleMap_apply] using hn

theorem hasSum_analytic_circle_inner_re {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ (analyticTaylorCoeff g k * conj (analyticTaylorCoeff f k)).re)
      (∫ t, (g (unitCircleParam t) * conj (f (unitCircleParam t))).re
        ∂AddCircle.haarAddCircle) := by
  have hc := (analyticCircleMap g hg).continuous.mul
    (Complex.continuous_conj.comp (analyticCircleMap f hf).continuous)
  have hi : Integrable (fun t ↦ g (unitCircleParam t) * conj (f (unitCircleParam t)))
      AddCircle.haarAddCircle :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := Complex.hasSum_re (hasSum_analytic_circle_inner hf hg)
  convert hs using 1
  exact (show (∫ t, (g (unitCircleParam t) * conj (f (unitCircleParam t))).re
    ∂AddCircle.haarAddCircle) =
      (∫ t, g (unitCircleParam t) * conj (f (unitCircleParam t))
        ∂AddCircle.haarAddCircle).re from integral_re hi)

theorem hasSum_sq_analyticTaylorCoeff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ ‖analyticTaylorCoeff f k‖ ^ 2)
      (∫ t, ‖f (unitCircleParam t)‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] using
    hasSum_analytic_circle_inner_re hf hf

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric
open scoped ComplexConjugate

/-- The maximum modulus principle for a polynomial on a closed disk. -/
theorem polynomial_norm_le_of_sphere (p : ℂ[X]) (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {B : ℝ}
    (hB : ∀ z : ℂ, ‖z - z₀‖ = ρ → ‖p.eval z‖ ≤ B) {z : ℂ} (hz : ‖z - z₀‖ ≤ ρ) :
    ‖p.eval z‖ ≤ B := by
  have hd : DiffContOnCl ℂ (fun w ↦ p.eval w) (ball z₀ ρ) :=
    (p.differentiable).diffContOnCl
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
  · intro w hw
    rw [frontier_ball z₀ hρ.ne'] at hw
    exact hB w (by simpa [dist_eq_norm] using hw)
  · rw [closure_ball z₀ hρ.ne']
    simpa [dist_eq_norm] using hz

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric MeasureTheory Polynomial Finset
open scoped ComplexConjugate

theorem integrable_sq_analytic_circle {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Integrable (fun t ↦ ‖f (unitCircleParam t)‖ ^ 2) AddCircle.haarAddCircle :=
  ((analyticCircleMap f hf).continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

noncomputable def coeffL2Norm (P : ℂ[X]) : ℝ :=
  Real.sqrt (∑ k ∈ P.support, ‖P.coeff k‖ ^ 2)

theorem coeffL2Norm_nonneg (P : ℂ[X]) : 0 ≤ coeffL2Norm P := Real.sqrt_nonneg _

theorem coeffL2Norm_sq (P : ℂ[X]) :
    coeffL2Norm P ^ 2 = ∑ k ∈ P.support, ‖P.coeff k‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg (fun _ _ ↦ sq_nonneg _))

theorem coeffL2Norm_sq_eq_range (L : ℕ) (P : ℂ[X]) (hP : P.degree < L) :
    coeffL2Norm P ^ 2 = ∑ k ∈ range L, ‖P.coeff k‖ ^ 2 := by
  rw [coeffL2Norm_sq]
  calc
    _ = ∑ i : Fin L, ‖P.coeff i.val‖ ^ 2 := by
      simpa only [Polynomial.sum_def] using
        (Polynomial.sum_fin (fun (_ : ℕ) (c : ℂ) ↦ ‖c‖ ^ 2) (fun _ ↦ by simp) hP).symm
    _ = _ := Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ‖P.coeff k‖ ^ 2) L

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric MeasureTheory

theorem coeffL2Norm_sq_circle (P : ℂ[X]) :
    coeffL2Norm P ^ 2 =
      ∫ t, ‖P.eval (unitCircleParam t)‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have hf : AnalyticOnNhd ℂ (fun z ↦ P.eval z) (closedBall 0 1) :=
    fun z _ ↦ P.differentiable.analyticAt z
  have hs := (hasSum_sq_analyticTaylorCoeff hf).tsum_eq
  simp only [analyticTaylorCoeff_polynomial] at hs
  rw [tsum_eq_sum (s := P.support) (fun k hk ↦ ?_)] at hs
  · rw [coeffL2Norm_sq]
    exact hs
  · have hz : P.coeff k = 0 := by
      by_contra hn
      exact hk (mem_support_iff.mpr hn)
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]

theorem coeffL2Norm_le_of_boundary (P Q : ℂ[X]) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ K * ‖Q.eval z‖) :
    coeffL2Norm P ≤ K * coeffL2Norm Q := by
  have hP : AnalyticOnNhd ℂ (fun z ↦ P.eval z) (closedBall 0 1) :=
    fun z _ ↦ P.differentiable.analyticAt z
  have hQ : AnalyticOnNhd ℂ (fun z ↦ Q.eval z) (closedBall 0 1) :=
    fun z _ ↦ Q.differentiable.analyticAt z
  have hi := integral_mono (integrable_sq_analytic_circle hP)
    ((integrable_sq_analytic_circle hQ).const_mul (K ^ 2)) (fun t ↦ ?_)
  · rw [integral_const_mul, ← coeffL2Norm_sq_circle P, ← coeffL2Norm_sq_circle Q] at hi
    have hn : 0 ≤ K * coeffL2Norm Q := mul_nonneg hK (coeffL2Norm_nonneg Q)
    nlinarith [coeffL2Norm_nonneg P]
  · simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (hbound _ (norm_unitCircleParam t)) 2

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem recurrence_prediction_identity (x : ℤ → ℂ) (D : ℂ[X])
    (hx : TwoSidedPolynomialRecurrence x D) {U ℓ : ℕ} (hℓ : 0 < ℓ)
    (hD : D.degree < (U + ℓ : ℕ))
    (hcoeff : ∀ j < ℓ, D.coeff j = (1 : ℂ[X]).coeff j) (k : ℤ) :
    x k = -∑ j ∈ range U, x (k + (ℓ + j : ℕ)) * D.coeff (ℓ + j) := by
  have hlow : (∑ j ∈ range ℓ, x (k + j) * D.coeff j) = x k := by
    calc
      _ = ∑ j ∈ range ℓ, x (k + j) * (1 : ℂ[X]).coeff j :=
        sum_congr rfl (fun j hj ↦ by rw [hcoeff j (mem_range.mp hj)])
      _ = _ := by simp [coeff_one, hℓ]
  have he := hx k
  rw [← Polynomial.sum_fin (fun j c ↦ x (k + j) * c) (fun _ ↦ mul_zero _) hD,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ x (k + j) * D.coeff j)] at he
  rw [Nat.add_comm U ℓ, sum_range_add, hlow] at he
  exact eq_neg_of_add_eq_zero_left he

theorem norm_recurrence_prediction_le (x : ℤ → ℂ) (D : ℂ[X])
    (hx : TwoSidedPolynomialRecurrence x D) {U ℓ : ℕ} (hℓ : 0 < ℓ)
    (hD : D.degree < (U + ℓ : ℕ))
    (hcoeff : ∀ j < ℓ, D.coeff j = (1 : ℂ[X]).coeff j) (k : ℤ)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ j < U, ‖x (k + (ℓ + j : ℕ))‖ ≤ K) :
    ‖x k‖ ≤ K * Real.sqrt U * coeffL2Norm D := by
  have htail : (∑ j ∈ range U, ‖D.coeff (ℓ + j)‖ ^ 2) ≤ coeffL2Norm D ^ 2 := by
    rw [coeffL2Norm_sq_eq_range (U + ℓ) D hD, Nat.add_comm U ℓ, sum_range_add]
    exact le_add_of_nonneg_left (sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have hcs := sum_mul_sq_le_sq_mul_sq (range U) (fun _ ↦ (1 : ℝ))
    (fun j ↦ ‖D.coeff (ℓ + j)‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
  have hs : (∑ j ∈ range U, ‖D.coeff (ℓ + j)‖) ≤ Real.sqrt U * coeffL2Norm D := by
    have hm := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (α := ℝ) U)
    have hr := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) U)
    have hn : 0 ≤ Real.sqrt U * coeffL2Norm D :=
      mul_nonneg (Real.sqrt_nonneg _) (coeffL2Norm_nonneg D)
    nlinarith [sq_nonneg ((∑ j ∈ range U, ‖D.coeff (ℓ + j)‖) -
      Real.sqrt U * coeffL2Norm D)]
  rw [recurrence_prediction_identity x D hx hℓ hD hcoeff k, norm_neg]
  calc
    _ ≤ ∑ j ∈ range U, ‖x (k + (ℓ + j : ℕ)) * D.coeff (ℓ + j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range U, K * ‖D.coeff (ℓ + j)‖ := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound j (mem_range.mp hj)) (norm_nonneg _)
    _ = K * ∑ j ∈ range U, ‖D.coeff (ℓ + j)‖ := (mul_sum _ _ _).symm
    _ ≤ K * (Real.sqrt U * coeffL2Norm D) := mul_le_mul_of_nonneg_left hs hK
    _ = _ := (mul_assoc _ _ _).symm

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric Finset
open scoped ComplexConjugate

/-- `∏_{c ∈ s} (1 - c z)`. -/
noncomputable def oneSubProd (s : Multiset ℂ) : ℂ[X] := (s.map fun c ↦ 1 - C c * X).prod

theorem eval_oneSubProd (s : Multiset ℂ) (z : ℂ) :
    (oneSubProd s).eval z = (s.map fun c ↦ 1 - c * z).prod := by
  rw [oneSubProd, eval_multiset_prod, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro c _; simp

theorem oneSubProd_add (s t : Multiset ℂ) : oneSubProd (s + t) = oneSubProd s * oneSubProd t := by
  simp [oneSubProd, Multiset.map_add, Multiset.prod_add]

theorem natDegree_oneSubProd_le (s : Multiset ℂ) : (oneSubProd s).natDegree ≤ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [oneSubProd]
  | cons c s ih =>
    rw [show c ::ₘ s = {c} + s by rfl, oneSubProd_add]
    refine (natDegree_mul_le).trans ?_
    have : (oneSubProd {c}).natDegree ≤ 1 := by
      simp only [oneSubProd, Multiset.map_singleton, Multiset.prod_singleton]
      refine (natDegree_sub_le _ _).trans ?_
      simp only [natDegree_one, zero_le, max_eq_right]
      exact (natDegree_C_mul_le c X).trans (by simp)
    rw [Multiset.card_add, Multiset.card_singleton]; omega

/-- A holomorphic logarithm of `∏ (1 - c z)` on the disk where every `|c z| < 1`. -/
theorem exists_log_oneSubProd (s : Multiset ℂ) {R : ℝ} (hs : ∀ c ∈ s, ‖c‖ * R ≤ 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧ G 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) R, Complex.exp (G z) = (oneSubProd s).eval z := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, differentiableOn_const _, rfl, fun z _ ↦ by simp [oneSubProd]⟩
  | cons c s ih =>
    obtain ⟨G, hG, hG0, hGe⟩ := ih (fun c' hc' ↦ hs c' (Multiset.mem_cons_of_mem hc'))
    have hc := hs c (Multiset.mem_cons_self _ _)
    have hlt : ∀ z ∈ ball (0 : ℂ) R, ‖c * z‖ < 1 := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      rw [norm_mul]
      rcases eq_or_lt_of_le (norm_nonneg c) with h0 | hpos
      · rw [← h0, zero_mul]; norm_num
      · calc ‖c‖ * ‖z‖ < ‖c‖ * R := mul_lt_mul_of_pos_left hz hpos
          _ ≤ 1 := hc
    have hslit : ∀ z ∈ ball (0 : ℂ) R, 1 - c * z ∈ Complex.slitPlane := by
      intro z hz
      rw [sub_eq_add_neg]
      exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact hlt z hz)
    refine ⟨fun z ↦ Complex.log (1 - c * z) + G z, ?_, ?_, ?_⟩
    · intro z hz
      apply DifferentiableWithinAt.add _ (hG z hz)
      apply DifferentiableAt.differentiableWithinAt
      exact DifferentiableAt.clog (f := fun z ↦ 1 - c * z) (by fun_prop) (hslit z hz)
    · simp [hG0]
    · intro z hz
      rw [Complex.exp_add, hGe z hz, Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz)),
        show c ::ₘ s = {c} + s by rfl, oneSubProd_add, eval_mul]
      simp [oneSubProd]

/-- The coefficients of the predictor polynomial `B`: `1/α` for the roots `|α| ≥ ρ` of `A` and
`ᾱ` for the roots `|α| < ρ`. -/
noncomputable def predictorCoeffs (A : ℂ[X]) (ρ : ℝ) : Multiset ℂ :=
  (A.roots.filter (fun α ↦ ρ ≤ ‖α‖)).map (·⁻¹) +
    (A.roots.filter (fun α ↦ ¬ ρ ≤ ‖α‖)).map (starRingEnd ℂ)

/-- The predictor polynomial `B(z) = ∏_{|α| ≥ ρ} (1 - z/α) ∏_{|α| < ρ} (1 - ᾱ z)`. -/
noncomputable def predictorPoly (A : ℂ[X]) (ρ : ℝ) : ℂ[X] := oneSubProd (predictorCoeffs A ρ)

theorem predictorPoly_eval_zero (A : ℂ[X]) (ρ : ℝ) : (predictorPoly A ρ).eval 0 = 1 := by
  rw [predictorPoly, eval_oneSubProd]; simp

theorem natDegree_predictorPoly_le (A : ℂ[X]) (ρ : ℝ) :
    (predictorPoly A ρ).natDegree ≤ A.natDegree := by
  refine (natDegree_oneSubProd_le _).trans (le_of_eq ?_)
  rw [predictorCoeffs, Multiset.card_add, Multiset.card_map, Multiset.card_map,
    ← Multiset.card_add, Multiset.filter_add_not, IsAlgClosed.card_roots_eq_natDegree]

theorem norm_predictorCoeffs_le {A : ℂ[X]} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∀ c ∈ predictorCoeffs A ρ, ‖c‖ * ρ ≤ 1 := by
  intro c hc
  rcases Multiset.mem_add.mp hc with h | h
  · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp h
    have hα' := (Multiset.mem_filter.mp hα).2
    have hαpos : 0 < ‖α‖ := lt_of_lt_of_le hρ hα'
    rw [norm_inv, inv_mul_le_iff₀ hαpos, mul_one]; exact hα'
  · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp h
    have hα' := (Multiset.mem_filter.mp hα).2
    rw [Complex.norm_conj]; push Not at hα'
    nlinarith [norm_nonneg α]

theorem eval_div_eval_zero_eq_prod {A : ℂ[X]} (hA0 : A.eval 0 ≠ 0) (z : ℂ) :
    A.eval z / A.eval 0 = (A.roots.map fun α ↦ 1 - α⁻¹ * z).prod := by
  have hA : A ≠ 0 := by rintro rfl; simp at hA0
  have hsplit := (IsAlgClosed.splits A).eq_prod_roots
  have hroot0 : ∀ α ∈ A.roots, α ≠ 0 := by
    intro α hα h; rw [h] at hα; exact hA0 ((mem_roots hA).mp hα)
  have e : ∀ w, A.eval w = A.leadingCoeff * (A.roots.map fun α ↦ w - α).prod := by
    intro w
    conv_lhs => rw [hsplit]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]; congr 2
    apply Multiset.map_congr rfl; intro α _; simp
  have e1 := e z
  have e0 : A.eval 0 = A.leadingCoeff * (A.roots.map fun α ↦ -α).prod := by
    rw [e 0]; congr 2; apply Multiset.map_congr rfl; intro α _; ring
  have hlc : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA
  rw [e1, e0, mul_div_mul_left _ _ hlc, ← Multiset.prod_map_div]
  congr 1; apply Multiset.map_congr rfl; intro α hα
  field_simp [hroot0 α hα]; ring

theorem norm_predictorPoly_le {A : ℂ[X]} (hA0 : A.eval 0 ≠ 0) {ρ : ℝ} (hρ1 : ρ ≤ 1) {z : ℂ}
    (hz : ‖z‖ = 1) : ‖(predictorPoly A ρ).eval z‖ ≤ ‖A.eval z‖ / ‖A.eval 0‖ := by
  classical
  have hA : A ≠ 0 := by rintro rfl; simp at hA0
  have hroot0 : ∀ α ∈ A.roots, α ≠ 0 := by
    intro α hα h; rw [h] at hα; exact hA0 ((mem_roots hA).mp hα)
  rw [← norm_div, eval_div_eval_zero_eq_prod hA0, predictorPoly, eval_oneSubProd,
    predictorCoeffs, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]
  conv_rhs => rw [← Multiset.filter_add_not (fun α ↦ ρ ≤ ‖α‖) A.roots]
  rw [Multiset.map_add, Multiset.prod_add, norm_mul, norm_mul]
  gcongr
  · exact le_of_eq rfl
  · rw [Multiset.norm_prod_map, Multiset.norm_prod_map]
    apply Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _)
    intro α hα
    have hαρ := (Multiset.mem_filter.mp hα).2
    have hα0 := hroot0 α (Multiset.mem_filter.mp hα).1
    push Not at hαρ
    have hz1 : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
    have e1 : 1 - (starRingEnd ℂ) α * z = z * (starRingEnd ℂ) (z - α) := by
      rw [map_sub]; linear_combination (-1 : ℂ) * hz1
    have e2 : 1 - α⁻¹ * z = (α - z) / α := by field_simp
    simp only [Function.comp]
    rw [e1, e2, norm_mul, hz, one_mul, Complex.norm_conj, norm_div, norm_sub_rev α z,
      le_div_iff₀ (norm_pos_iff.mpr hα0)]
    have : ‖α‖ ≤ 1 := by linarith
    exact mul_le_of_le_one_right (norm_nonneg _) this

theorem roots_oneSubProd_inv (s : Multiset ℂ) (hs : ∀ α ∈ s, α ≠ 0) :
    (oneSubProd (s.map (·⁻¹))).roots = s := by
  rw [oneSubProd, Multiset.map_map, roots_multiset_prod]
  · rw [Multiset.bind_map]
    conv_rhs => rw [← Multiset.map_id' s, ← Multiset.bind_singleton]
    apply Multiset.bind_congr
    intro α hα
    simp only [Function.comp]
    have h : 1 - C α⁻¹ * X = C (-α⁻¹) * (X - C α) := by
      rw [mul_sub, ← C_mul]; field_simp [hs α hα]; simp [C_neg]; ring
    rw [h, roots_C_mul _ (neg_ne_zero.mpr (inv_ne_zero (hs α hα))), roots_X_sub_C]
  · rw [Multiset.mem_map]; rintro ⟨α, _, h⟩
    have := congrArg (eval 0) h; simp at this

/-- The minimal polynomial of a sequence annihilated by `A` divides the predictor polynomial when
all its roots have modulus at least `ρ`. -/
theorem dvd_predictorPoly {A Pv : ℂ[X]} (hA0 : A.eval 0 ≠ 0) (hPv : Pv ≠ 0) (hdvd : Pv ∣ A)
    {ρ : ℝ} (hroots : ∀ a ∈ Pv.roots, ρ ≤ ‖a‖) : Pv ∣ predictorPoly A ρ := by
  classical
  have hA : A ≠ 0 := by rintro rfl; simp at hA0
  have hroot0 : ∀ α ∈ A.roots, α ≠ 0 := by
    intro α hα h; rw [h] at hα; exact hA0 ((mem_roots hA).mp hα)
  have hB0 : predictorPoly A ρ ≠ 0 := by
    intro h; have := predictorPoly_eval_zero A ρ; rw [h, eval_zero] at this; exact zero_ne_one this
  apply Splits.dvd_of_roots_le_roots (IsAlgClosed.splits Pv) hPv
  have hbig : A.roots.filter (fun α ↦ ρ ≤ ‖α‖) ≤ (predictorPoly A ρ).roots := by
    rw [predictorPoly, predictorCoeffs, oneSubProd_add] at hB0 ⊢
    rw [roots_mul hB0, roots_oneSubProd_inv _ (fun α hα ↦ hroot0 α (Multiset.mem_filter.mp hα).1)]
    exact Multiset.le_add_right _ _
  refine le_trans ?_ hbig
  have h1 : Pv.roots ≤ A.roots := roots.le_of_dvd hA hdvd
  calc Pv.roots = Pv.roots.filter (fun α ↦ ρ ≤ ‖α‖) :=
        (Multiset.filter_eq_self.mpr hroots).symm
    _ ≤ A.roots.filter (fun α ↦ ρ ≤ ‖α‖) := Multiset.filter_le_filter _ h1

theorem norm_eval_predictorPoly_le {A : ℂ[X]} (hA0 : 1 ≤ ‖A.eval 0‖) {ρ h : ℝ} (hρ1 : ρ ≤ 1)
    (hAh : coeffL1Norm A ≤ Real.exp h) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(predictorPoly A ρ).eval z‖ ≤ Real.exp h := by
  have hA0' : A.eval 0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hA0; norm_num at hA0
  refine polynomial_norm_le_of_sphere _ 0 one_pos (fun w hw ↦ ?_) (by simpa using hz)
  rw [sub_zero] at hw
  refine (norm_predictorPoly_le hA0' hρ1 hw).trans ?_
  calc ‖A.eval w‖ / ‖A.eval 0‖ ≤ ‖A.eval w‖ := div_le_self (norm_nonneg _) hA0
    _ ≤ coeffL1Norm A := norm_eval_le_coeffL1Norm A hw
    _ ≤ _ := hAh

/-- Borel–Carathéodory for the logarithm of `B`: `|1/B(z)| ≤ exp(2h|z|/(ρ - |z|))` on
`|z| < ρ`. -/
theorem norm_inv_predictorPoly_le {A : ℂ[X]} (hA0 : 1 ≤ ‖A.eval 0‖) {ρ h : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hh : 0 < h) (hAh : coeffL1Norm A ≤ Real.exp h) {z : ℂ} (hz : ‖z‖ < ρ) :
    (predictorPoly A ρ).eval z ≠ 0 ∧
      ‖((predictorPoly A ρ).eval z)⁻¹‖ ≤ Real.exp (2 * h * ‖z‖ / (ρ - ‖z‖)) := by
  obtain ⟨G, hG, hG0, hGe⟩ :=
    exists_log_oneSubProd (predictorCoeffs A ρ) (norm_predictorCoeffs_le hρ hρ1)
  have hzb : z ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr hz
  have hre : Set.MapsTo G (ball 0 ρ) {w | w.re ≤ h} := by
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := ((mem_ball_zero_iff.mp hw).le).trans hρ1
    have h1 := norm_eval_predictorPoly_le hA0 hρ1 hAh hw1
    rw [predictorPoly, ← hGe w hw, Complex.norm_exp] at h1
    exact Real.exp_le_exp.mp h1
  have hbc := Complex.borelCaratheodory_zero hh hG hre hρ hzb hG0
  rw [predictorPoly, ← hGe z hzb]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [← Complex.exp_neg, Complex.norm_exp, Complex.neg_re]
  refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hbc))

theorem differentiableOn_inv_predictorPoly {A : ℂ[X]} (hA0 : 1 ≤ ‖A.eval 0‖) {ρ h : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hh : 0 < h) (hAh : coeffL1Norm A ≤ Real.exp h) :
    DifferentiableOn ℂ (fun z ↦ ((predictorPoly A ρ).eval z)⁻¹) (ball 0 ρ) := by
  intro z hz
  exact ((predictorPoly A ρ).differentiable z).inv
    (norm_inv_predictorPoly_le hA0 hρ hρ1 hh hAh (mem_ball_zero_iff.mp hz)).1
    |>.differentiableWithinAt

/-- The Taylor coefficients of `1/B`: `|[z^j](1/B)| ≤ ρ^{-j} e^{2√(2hj)}`. -/
theorem norm_taylor_inv_predictorPoly_le {A : ℂ[X]} (hA0 : 1 ≤ ‖A.eval 0‖) {ρ h : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hh : 0 < h) (hAh : coeffL1Norm A ≤ Real.exp h) (j : ℕ) :
    ‖analyticTaylorCoeff (fun z ↦ ((predictorPoly A ρ).eval z)⁻¹) j‖ ≤
      ρ⁻¹ ^ j * Real.exp (2 * Real.sqrt (2 * h * j)) := by
  rcases j.eq_zero_or_pos with rfl | hj
  · simp [analyticTaylorCoeff, predictorPoly_eval_zero]
  obtain ⟨r, hr, hr1, hopt⟩ := exists_predictor_cauchy_radius (by positivity : 0 < 2 * h) hj
  have hρr : 0 < ρ * r := by positivity
  have hρrρ : ρ * r < ρ := by nlinarith
  have hdiff := (differentiableOn_inv_predictorPoly hA0 hρ hρ1 hh hAh).diffContOnCl_ball
    (closedBall_subset_ball hρrρ)
  have hbd : ∀ z ∈ sphere (0 : ℂ) (ρ * r), ‖((predictorPoly A ρ).eval z)⁻¹‖ ≤
      Real.exp (2 * h * r / (1 - r)) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ((norm_inv_predictorPoly_le hA0 hρ hρ1 hh hAh (by rw [hz]; exact hρrρ)).2).trans
      (le_of_eq ?_)
    rw [hz]; congr 1; field_simp
  refine (norm_analyticTaylorCoeff_le_radius hρr hdiff hbd j).trans ?_
  calc Real.exp (2 * h * r / (1 - r)) / (ρ * r) ^ j = ρ⁻¹ ^ j *
        (Real.exp (2 * h * r / (1 - r)) / r ^ j) := by rw [mul_pow, inv_pow]; field_simp
    _ ≤ _ := by gcongr

/-- One side of Lemma `lem:recurrence-prediction`, for a complex annihilator `A` with
`|A(0)| ≥ 1` and `‖A‖₁ ≤ e^h`: prediction to the left of the observed block. -/
theorem prediction_left__sol {v : ℤ → ℂ} {Pv : ℂ[X]} (hPm : Pv.Monic)
    (hvP : TwoSidedPolynomialRecurrence v Pv) {η : ℝ}
    (hη : 0 ≤ η) (hroots : ∀ a ∈ Pv.roots, Real.exp (-η) ≤ ‖a‖) (A : ℂ[X]) (hPA : Pv ∣ A)
    (ha : 1 ≤ A.natDegree) (hA0 : 1 ≤ ‖A.coeff 0‖)
    {h : ℝ} (hh : 1 ≤ h) (hAh : coeffL1Norm A ≤ Real.exp h) {V : ℝ} (k₀ : ℤ)
    (hobs : ∀ i : ℕ, i < A.natDegree → ‖v (k₀ + i)‖ ≤ V) (b : ℕ) (hb : 1 ≤ b) :
    ‖v (k₀ - b)‖ ≤ predictionBound V A.natDegree b h η := by
  set a := A.natDegree with ha_def
  set ρ := Real.exp (-η) with hρ_def
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hh0 : 0 < h := by linarith
  have hA0' : 1 ≤ ‖A.eval 0‖ := by rwa [← coeff_zero_eq_eval_zero]
  have hAe0 : A.eval 0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hA0'; norm_num at hA0'
  have hV : 0 ≤ V := (norm_nonneg _).trans (hobs 0 (by omega))
  set B := predictorPoly A ρ with hB
  set f : ℂ → ℂ := fun z ↦ (B.eval z)⁻¹ with hf
  have hfan : AnalyticAt ℂ f 0 :=
    (differentiableOn_inv_predictorPoly hA0' hρ hρ1 hh0 hAh).analyticAt (ball_mem_nhds 0 hρ)
  set w := analyticTaylorPolynomial f b with hw
  set D := B * w with hD
  have hcoeff : ∀ j < b, D.coeff j = (1 : ℂ[X]).coeff j := by
    intro j hj
    rw [hD, mul_analyticTaylorPolynomial_coeff B hfan hj]
    have hev : (fun z ↦ B.eval z * f z) =ᶠ[nhds 0] fun z ↦ (1 : ℂ[X]).eval z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
      rw [eval_one]
      exact mul_inv_cancel₀
        (norm_inv_predictorPoly_le hA0' hρ hρ1 hh0 hAh (mem_ball_zero_iff.mp hz)).1
    rw [analyticTaylorCoeff_congr hev, analyticTaylorCoeff_polynomial]
  have hwn : w.natDegree < b := by
    by_cases hw0 : w = 0
    · rw [hw0, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt hw0).mpr (analyticTaylorPolynomial_degree_lt f b)
  have hdeg : D.degree < (b + a : ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    have h1 : B.natDegree ≤ a := natDegree_predictorPoly_le A ρ
    have h2 : D.natDegree < b + a := natDegree_mul_le.trans_lt (by omega)
    exact_mod_cast h2
  have hvD : TwoSidedPolynomialRecurrence v D :=
    hvP.of_dvd ((dvd_predictorPoly hAe0 hPm.ne_zero hPA hroots).trans
      (dvd_mul_right B w))
  have hpred := norm_recurrence_prediction_le v D hvD (U := a) (ℓ := b) (by omega)
    (by rw [Nat.add_comm]; exact hdeg) hcoeff (k₀ - b) hV (fun j hj ↦ by
      have e : k₀ - (b : ℤ) + ((b + j : ℕ) : ℤ) = k₀ + j := by push_cast; ring
      rw [e]; exact hobs j hj)
  have hDw : coeffL2Norm D ≤ Real.exp h * coeffL2Norm w :=
    coeffL2Norm_le_of_boundary D w (Real.exp_pos h).le (fun z hz ↦ by
      rw [hD, eval_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_eval_predictorPoly_le hA0' hρ1 hAh hz.le)
        (norm_nonneg _))
  have hw2 : coeffL2Norm w ≤ Real.sqrt b * Real.exp (η * b + 2 * Real.sqrt (2 * h * b)) := by
    have hsq : coeffL2Norm w ^ 2 ≤
        (Real.sqrt b * Real.exp (η * b + 2 * Real.sqrt (2 * h * b))) ^ 2 := by
      rw [coeffL2Norm_sq_eq_range b w (analyticTaylorPolynomial_degree_lt f b), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ j ∈ range b, ‖w.coeff j‖ ^ 2 ≤
            ∑ _j ∈ range b, Real.exp (η * b + 2 * Real.sqrt (2 * h * b)) ^ 2 := by
            apply sum_le_sum
            intro j hj
            have hjb : j < b := mem_range.mp hj
            apply pow_le_pow_left₀ (norm_nonneg _)
            rw [hw, analyticTaylorPolynomial_coeff hjb]
            refine (norm_taylor_inv_predictorPoly_le hA0' hρ hρ1 hh0 hAh j).trans ?_
            rw [hρ_def, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hjbR : (j : ℝ) ≤ b := by exact_mod_cast hjb.le
            have : Real.sqrt (2 * h * j) ≤ Real.sqrt (2 * h * b) :=
              Real.sqrt_le_sqrt (by nlinarith)
            nlinarith
        _ = b * Real.exp (η * b + 2 * Real.sqrt (2 * h * b)) ^ 2 := by simp
    exact (pow_le_pow_iff_left₀ (coeffL2Norm_nonneg w) (by positivity) two_ne_zero).mp hsq
  calc ‖v (k₀ - b)‖ ≤ V * Real.sqrt a * coeffL2Norm D := hpred
    _ ≤ V * Real.sqrt a * (Real.exp h *
          (Real.sqrt b * Real.exp (η * b + 2 * Real.sqrt (2 * h * b)))) := by
        gcongr
        exact hDw.trans (mul_le_mul_of_nonneg_left hw2 (Real.exp_pos h).le)
    _ = predictionBound V a b h η := by
        rw [predictionBound, Real.sqrt_mul (Nat.cast_nonneg _)]
        simp only [Real.exp_add]
        ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.prediction_left__sol := @SymBoolFunc.prediction_left__sol

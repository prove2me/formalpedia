-- Prove2me | solution 1 for CVQKD.Operator.lintegral_manuscriptMeasure_singularSquares
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:28.876727+00:00
-- url     : https://prove2.me/submissions/4e43e8a5-bf34-4f1a-b4d4-7c2f1cb883dd

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_fa.hex_63.Def_CVQKD_Operator_ColumnRadial
import Definitions.hex_87.hex_73.Def_CVQKD_Operator_RadialMass
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_d1.hex_26.Thm_CVQKD_Operator_lintegral_column_eq_unordered
import Theorems.hex_6f.hex_70.Thm_CVQKD_Operator_lintegral_matrix_gram_columns
import Theorems.hex_53.hex_2e.Thm_CVQKD_Operator_matrixBall_iff_singularSquares
import Theorems.hex_73.hex_55.Thm_CVQKD_Operator_radialInvariantLift_matrix
import Theorems.hex_15.hex_df.Thm_CVQKD_Operator_radialInvariantLift_sum_prod

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

/-- Ordinary entry-volume pushforward for every symmetric measurable
nonnegative function of the actual squared singular values. Unordered
coordinates have coefficient π⁴/2; the spectral indexing need not be ordered. -/
private theorem lintegral_singularSquares
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    (∫⁻ A : ParameterMatrix, F (singularSquareX A) (singularSquareY A)) =
      ENNReal.ofReal (Real.pi^4/2) * ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioi 0,
        ENNReal.ofReal ((p.1-p.2)^2) * F p.1 p.2 := by
  calc
    _ = ∫⁻ A : ParameterMatrix, radialInvariantLift F
        ((A.conjTranspose*A).trace.re) (Complex.normSq A.det) := by
      apply lintegral_congr
      intro A
      exact (radialInvariantLift_matrix F hsym A).symm
    _ = _ := by
      rw [lintegral_matrix_gram_columns _ (measurable_radialInvariantLift F hF),
        lintegral_column_eq_unordered _ (measurable_radialInvariantLift F hF)]
      simp_rw [radialInvariantLift_sum_prod F hsym]
      rw [← mul_assoc, ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv]
      norm_num

private theorem measurable_symmetric_singularSquares
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    Measurable (fun A : ParameterMatrix => F (singularSquareX A) (singularSquareY A)) := by
  have hm : Measurable (fun A : ParameterMatrix =>
      (((A.conjTranspose*A).trace.re),Complex.normSq A.det)) := by fun_prop
  convert! (measurable_radialInvariantLift F hF).comp hm using 1
  funext A
  exact (radialInvariantLift_matrix F hsym A).symm
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ)
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    (∫⁻ A, F (singularSquareX A) (singularSquareY A) ∂manuscriptMeasure n) =
      ∫⁻ p in Gaussian.unitSquare, ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) *
        F p.1 p.2 ∂(volume.prod volume) := by
  let s : Set (ℝ × ℝ) := Iio 1 ×ˢ Iio 1
  let G : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    s.indicator (fun p => ENNReal.ofReal (radialParameterDensity n p.1 p.2) * F p.1 p.2) (x,y)
  have hρ : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (radialParameterDensity n p.1 p.2)) := by
    unfold radialParameterDensity
    fun_prop
  have hG : Measurable (Function.uncurry G) :=
    (hρ.mul hF).indicator (measurableSet_Iio.prod measurableSet_Iio)
  have hGsym : ∀ x y, G x y = G y x := by
    intro x y
    have he : radialParameterDensity n x y = radialParameterDensity n y x := by
      simp only [radialParameterDensity, mul_comm (1-x) (1-y)]
    dsimp [G, s]
    by_cases h : x < 1 ∧ y < 1
    · simp [indicator, h.1, h.2, he, hsym x y]
    · have h' : ¬(y < 1 ∧ x < 1) := by tauto
      simp [indicator, h, h']
  have hρA : Measurable (fun A : ParameterMatrix => ENNReal.ofReal
      (Gaussian.aN n / Real.pi^4 * (normalizingDeterminant A)⁻¹^4)) :=
    (measurable_const.mul (continuous_normalizingDeterminant.measurable.inv.pow_const 4)).ennreal_ofReal
  rw [manuscriptMeasure, lintegral_withDensity_eq_lintegral_mul _ hρA
    (measurable_symmetric_singularSquares F hF hsym),
    ← lintegral_indicator measurableSet_matrixBall]
  have hleft : (∫⁻ A : ParameterMatrix, matrixBall.indicator
      (fun A => ENNReal.ofReal (Gaussian.aN n / Real.pi^4 * (normalizingDeterminant A)⁻¹^4) *
        F (singularSquareX A) (singularSquareY A)) A) =
      ∫⁻ A : ParameterMatrix, G (singularSquareX A) (singularSquareY A) := by
    apply lintegral_congr
    intro A
    by_cases hA : A ∈ matrixBall
    · have hxy := (matrixBall_iff_singularSquares A).mp hA
      simp [G, s, indicator, hA, hxy.1, hxy.2, radialParameterDensity, normalizingDeterminant]
    · have hxy := mt (matrixBall_iff_singularSquares A).mpr hA
      simp [G, s, indicator, hA, hxy]
  change (∫⁻ A : ParameterMatrix, matrixBall.indicator
      (fun A => ENNReal.ofReal (Gaussian.aN n / Real.pi^4 * (normalizingDeterminant A)⁻¹^4) *
        F (singularSquareX A) (singularSquareY A)) A) = _
  rw [hleft, lintegral_singularSquares G hG hGsym,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioi 0, s.indicator
        (fun p => ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) * F p.1 p.2) p := by
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ s
      · dsimp only [G]
        rw [indicator_of_mem hp, indicator_of_mem hp]
        rw [← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi^4/2),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.pi^4/2)*(p.1-p.2)^2),
          ← radialDensity_eq_parameterDensity]
      · dsimp only [G]
        rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero, mul_zero]
    _ = _ := by
      rw [lintegral_indicator (measurableSet_Iio.prod measurableSet_Iio),
        Measure.restrict_restrict (measurableSet_Iio.prod measurableSet_Iio)]
      have hs : s ∩ (Ioi (0:ℝ) ×ˢ Ioi 0) = Gaussian.unitSquare := by
        ext p
        simp only [s, Gaussian.unitSquare, mem_inter_iff, mem_prod, mem_Iio, mem_Ioi, mem_Ioo]
        tauto
      rw [hs]
      rfl

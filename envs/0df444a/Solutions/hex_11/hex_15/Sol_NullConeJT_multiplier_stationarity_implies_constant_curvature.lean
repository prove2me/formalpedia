-- Prove2me | solution 1 for NullConeJT.multiplier_stationarity_implies_constant_curvature
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:57:32.146136+00:00
-- url     : https://prove2.me/submissions/8f2da184-c590-43f7-92a7-e2c2c53b66a8

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set Function NullConeJT
open scoped Topology ContDiff

theorem solution (D : Set Point) (openD : IsOpen D) (e0 e1 spin : OneForm)
    (L : ℝ) (radius : 0 < L) (multipliers : Fin 3 → Point → ℝ)
    (φ : Point → ℝ) (boundary : ℝ)
    (nondegenerate : ∀ p ∈ D, wedge (e0 p) (e1 p) ≠ 0)
    (continuousConstraints : ∀ i, ContinuousOn (fun p => constraints e0 e1 spin L p i) D)
    (integrableDensity : IntegrableOn (density e0 e1 spin L multipliers φ) D)
    (stationary : ∀ (i : Fin 3) (test : Point → ℝ), ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ D →
      HasDerivAt (fun t => action D e0 e1 spin L
        (Function.update multipliers i (fun p => multipliers i p + t * test p)) φ boundary) 0 0) :
    ∀ p ∈ D, (∀ i, constraints e0 e1 spin L p i = 0) ∧
      scalarCurvature e0 e1 spin p = -2 / L^2 := by
  have residuals (i : Fin 3) : Set.EqOn (fun p => constraints e0 e1 spin L p i) (fun _ => 0) D := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure Point)) ?_ openD (continuousConstraints i) continuousOn_const
    apply (ae_restrict_iff' openD.measurableSet).mpr
    refine openD.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((continuousConstraints i).locallyIntegrableOn openD.measurableSet) ?_
    intro test smooth compact supp
    let G := fun p => test p * constraints e0 e1 spin L p i
    have vanish (p : Point) (hp : p ∉ tsupport test) : G p = 0 := by
      have hz : test p = 0 := by
        by_contra hn
        exact hp (subset_closure (show p ∈ Function.support test from hn))
      simp [G, hz]
    have compactInt : IntegrableOn G (tsupport test) :=
      ((smooth.continuous.continuousOn).mul ((continuousConstraints i).mono supp)).integrableOn_compact compact
    have indicator : (tsupport test).indicator G = G := by
      funext p
      by_cases hp : p ∈ tsupport test
      · exact Set.indicator_of_mem hp G
      · rw [Set.indicator_of_notMem hp, vanish p hp]
    have integrated : Integrable G := by
      rw [← indicator]
      exact (integrable_indicator_iff compact.measurableSet).2 compactInt
    have densityChange (t : ℝ) :
        density e0 e1 spin L (Function.update multipliers i (fun p => multipliers i p + t * test p)) φ =
        fun p => density e0 e1 spin L multipliers φ p + t * G p := by
      funext p
      fin_cases i <;> simp [density, G, Fin.sum_univ_three] <;> ring
    have changed : (fun t => action D e0 e1 spin L
        (Function.update multipliers i (fun p => multipliers i p + t * test p)) φ boundary) =
        fun t => action D e0 e1 spin L multipliers φ boundary + t * (∫ p in D, G p) := by
      funext t
      unfold action
      rw [densityChange, integral_add integrableDensity (integrated.integrableOn.const_mul t),
        integral_const_mul]
      ring
    have derivative : HasDerivAt (fun t => action D e0 e1 spin L
        (Function.update multipliers i (fun p => multipliers i p + t * test p)) φ boundary)
        (∫ p in D, G p) 0 := by
      rw [changed]
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (∫ p in D, G p)).const_add
        (action D e0 e1 spin L multipliers φ boundary))
    have hzero := derivative.unique (stationary i test smooth compact supp)
    have whole : (∫ p in D, G p) = ∫ p, G p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => vanish p (fun hm => hp (supp hm)))
    simpa only [whole, smul_eq_mul, G] using hzero
  intro p hp
  refine ⟨fun i => residuals i hp, ?_⟩
  have h := residuals (2 : Fin 3) hp
  change exterior spin p + (L ^ 2)⁻¹ * wedge (e0 p) (e1 p) = 0 at h
  rw [scalarCurvature, eq_neg_of_add_eq_zero_left h]
  field_simp [radius.ne', nondegenerate p hp]

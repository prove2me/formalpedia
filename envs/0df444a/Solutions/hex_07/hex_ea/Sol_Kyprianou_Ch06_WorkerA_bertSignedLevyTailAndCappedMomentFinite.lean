-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertSignedLevyTailAndCappedMomentFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:38:13.856508+00:00
-- url     : https://prove2.me/submissions/de906941-f9ee-4e9a-b5ed-997aa39d7be5

import Theorems.hex_d7.hex_c1.Thm_levy_foundations_finiteTail
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Theorems.hex_75.hex_31.Thm_Kyprianou_Ch05_bvMinAbsIntegrableV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- The positive and reflected negative signed Lévy measures have finite tails and finite capped moments. -/
theorem solution (nu : Measure Real) (hnu : IsLevyMeasure nu)
    (hBV : (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤) :
    let U := nu.restrict (Ioi (0 : Real))
    let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
    (∀ x > 0, U (Ici x) < ⊤ ∧ V (Ici x) < ⊤) ∧
    (∀ x > 0, (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂U) < ⊤ ∧
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂V) < ⊤) ∧
    (∀ᵐ x ∂U, 0 < x) ∧ (∀ᵐ x ∂V, 0 < x) := by
  let U := nu.restrict (Ioi (0 : Real))
  let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
  have htail (x : Real) (hx : 0 < x) :=
    levy_foundations_finiteTail nu (IsLevyMeasure.isLevyMeasure_iff.mp hnu) hx
  have hU : ∀ᵐ x ∂U, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hV : ∀ᵐ x ∂V, 0 < x := by
    rw [show V = (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x) from rfl,
      ae_map_iff measurable_neg.aemeasurable measurableSet_Ioi]
    filter_upwards [ae_restrict_mem (μ := nu) measurableSet_Iio] with x hx
    exact neg_pos.mpr hx
  have hm := Kyprianou.Ch05.bvMinAbsIntegrableV1 nu hnu hBV
  have hmoment (x : Real) (hx : 0 < x) :
      (∫⁻ u, ENNReal.ofReal (min x |u|) ∂nu) < ⊤ := by
    have hbound : Integrable (fun u : Real => min x |u|) nu := by
      apply (hm.const_mul (max 1 x)).mono'
      · exact (by fun_prop : Measurable (fun u : Real => min x |u|)).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min hx.le (abs_nonneg u))]
        rcases le_total |u| 1 with h|h
        · rw [min_eq_right h]
          exact (min_le_right x |u|).trans
            (le_mul_of_one_le_left (abs_nonneg u) (le_max_left 1 x))
        · rw [min_eq_left h,mul_one]
          exact (min_le_left x |u|).trans (le_max_right 1 x)
    exact (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun u => le_min hx.le (abs_nonneg u))).mp hbound.2
  refine ⟨?_,?_,hU,hV⟩
  · intro x hx
    have hp : U (Ici x) ≤ nu {u : Real | x ≤ |u|} := by
      rw [show U = nu.restrict (Ioi (0 : Real)) from rfl,
        Measure.restrict_apply measurableSet_Ici]
      exact measure_mono fun u hu => hu.1.trans (le_abs_self u)
    have hn : V (Ici x) ≤ nu {u : Real | x ≤ |u|} := by
      rw [show V = (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x) from rfl,
        Measure.map_apply measurable_neg measurableSet_Ici,
        Measure.restrict_apply (measurable_neg measurableSet_Ici)]
      exact measure_mono fun u hu => hu.1.trans (neg_le_abs u)
    exact ⟨hp.trans_lt (htail x hx),hn.trans_lt (htail x hx)⟩
  · intro x hx
    have hp : (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂U) ≤
        ∫⁻ u, ENNReal.ofReal (min x |u|) ∂nu := by
      calc
        _ ≤ ∫⁻ u, ENNReal.ofReal (min x |u|) ∂U := by
          exact lintegral_mono' Measure.restrict_le_self
            (fun u => ENNReal.ofReal_le_ofReal (min_le_min_left x (le_abs_self u)))
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    have hn : (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂V) ≤
        ∫⁻ u, ENNReal.ofReal (min x |u|) ∂nu := by
      calc
        _ ≤ ∫⁻ u, ENNReal.ofReal (min x u) ∂V := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ∫⁻ u in Iio (0 : Real), ENNReal.ofReal (min x (-u)) ∂nu := by
          rw [show V = (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x) from rfl,
            lintegral_map (by fun_prop) measurable_neg]
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self
          (fun u => ENNReal.ofReal_le_ofReal (min_le_min_left x (neg_le_abs u)))
    exact ⟨hp.trans_lt (hmoment x hx),hn.trans_lt (hmoment x hx)⟩

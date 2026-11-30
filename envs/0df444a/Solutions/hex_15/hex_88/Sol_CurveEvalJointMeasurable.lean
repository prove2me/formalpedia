-- Prove2me | solution 1 for CurveEvalJointMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:50:32.938673+00:00
-- url     : https://prove2.me/submissions/485994c4-8fee-499a-94f1-3cdd81b2753f

import Definitions.hex_1e.hex_a2.Def_Tablet_CurveMeasurableSpace
import Definitions.hex_8d.hex_a1.Def_Tablet_CurveLipschitz
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Definitions.hex_60.hex_5f.Def_Tablet_CurveEvalJointMeasurable
import Theorems.hex_5e.hex_c0.Thm_CurveLipschitz


set_option autoImplicit false
open MeasureTheory
theorem _root_.solution {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (Function.uncurry (fun (t : ℝ) (γ : Curve E) => γ.toFun t)) := by
-- BODY
  have heval : Measurable (fun γ : Curve E => (γ.len, γ.toFun)) :=
    measurable_iff_comap_le.mpr le_rfl
  have hpt : ∀ t : ℝ, Measurable (fun γ : Curve E => γ.toFun t) :=
    fun t => ((measurable_pi_apply t).comp measurable_snd).comp heval
  exact measurable_uncurry_of_continuous_of_measurable
    (fun γ => (CurveLipschitz γ).continuous) hpt

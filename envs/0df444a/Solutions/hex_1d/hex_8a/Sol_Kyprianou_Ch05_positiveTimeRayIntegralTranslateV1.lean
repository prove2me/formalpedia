-- Prove2me | solution 1 for Kyprianou.Ch05.positiveTimeRayIntegralTranslateV1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T21:56:08.105373+00:00
-- url     : https://prove2.me/submissions/708b99f9-2f8c-46bb-9a4e-c68b0e9ce28e

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.ENNReal.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped NNReal
open scoped ENNReal
open Set
open MeasureTheory

set_option autoImplicit false

theorem solution (a : ℝ) (g : ℝ → ENNReal) (hg : Measurable g) :
    (∫⁻ t in Ioi a, g t ∂volume) = ∫⁻ s in Ioi (0 : ℝ), g (a+s) ∂volume := by
  classical
  have hT : MeasurePreserving (fun s : ℝ => a + s) volume volume := by
    first
    | apply measurePreserving_add_left <;> infer_instance
    | apply Measure.measurePreserving_add_left <;> infer_instance
    | exact?
  have hI : Measurable ((Ioi a).indicator g) := hg.indicator measurableSet_Ioi
  have htrans : (∫⁻ t, (Ioi a).indicator g t ∂volume) =
      ∫⁻ s, (Ioi a).indicator g (a + s) ∂volume := by
    first
    | exact (hT.lintegral_comp hI).symm
    | exact (hT.lintegral_comp hI.aemeasurable).symm
    | rw [← lintegral_map hI hT.measurable, hT.map_eq]
  have hpoint (s : ℝ) : (Ioi a).indicator g (a + s) =
      (Ioi (0 : ℝ)).indicator (fun u => g (a + u)) s := by
    have hlt : a < a + s ↔ 0 < s := by
      constructor <;> intro H <;> linarith only [H]
    by_cases hs : 0 < s <;> simp [Set.indicator, Set.piecewise, Set.mem_Ioi, hlt, hs]
  simpa only [hpoint, lintegral_indicator, measurableSet_Ioi] using htrans

-- Prove2me | solution 2 for Newton.aemeasurable_smul_measure_of_aemeasurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:30.152733+00:00
-- url     : https://prove2.me/submissions/5ae4bf0e-b084-4932-af69-342b82b0c03b

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Definitions.hex_de.hex_9b.Def_Newton_Analysis_Convolution_Basic
import Definitions.hex_02.hex_66.Def_Newton_Analysis_Convolution_Minkowski
import Definitions.hex_99.hex_8c.Def_Newton_Analysis_Convolution_Bounds
set_option autoImplicit false
open MeasureTheory Complex NNReal
open scoped ENNReal ContDiff Pointwise
open Newton
variable {n : ℕ}
theorem solution
    {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (μ : Measure α) (c : ℝ≥0∞)
    (hf : AEMeasurable f μ) : AEMeasurable f (c • μ) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const

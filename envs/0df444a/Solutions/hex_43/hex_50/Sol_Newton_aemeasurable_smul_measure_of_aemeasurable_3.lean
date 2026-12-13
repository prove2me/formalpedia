-- Prove2me | solution 3 for Newton.aemeasurable_smul_measure_of_aemeasurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:27:01.366329+00:00
-- url     : https://prove2.me/submissions/26c399aa-9a4b-4549-8ed6-e7d2d143d64f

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold AEMeasurable; first | fun_prop | continuity | measurability | simp_all | aesop)

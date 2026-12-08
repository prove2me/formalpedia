-- Prove2me | solution 2 for SumProduct.measurable_cubeSumLawSuccDensity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:50.003505+00:00
-- url     : https://prove2.me/submissions/9b17db0e-db97-4b08-bfde-e75a9b3cb724

import Definitions.hex_84.hex_4e.Def_SumProduct_CubeSection
import Definitions.hex_26.hex_12.Def_SumProduct_SincIntegral
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Probability.Independence.CharacteristicFunction
import Definitions.hex_69.hex_f3.Def_SumProduct_CubeSectionCore
set_option autoImplicit true
open MeasureTheory
open scoped ENNReal MeasureTheory FourierTransform
open SumProduct
noncomputable section
theorem solution (n : ℕ) :
    Measurable (cubeSumLawSuccDensity n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold cubeSumLawSuccDensity; first | fun_prop | continuity | measurability | simp_all | aesop)

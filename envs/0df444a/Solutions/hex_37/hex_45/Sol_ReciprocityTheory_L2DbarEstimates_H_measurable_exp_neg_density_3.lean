-- Prove2me | solution 3 for ReciprocityTheory.L2DbarEstimates.H.measurable_exp_neg_density
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:17:01.671574+00:00
-- url     : https://prove2.me/submissions/786d6298-acc6-4355-9643-7c8088883ace

import Definitions.hex_ed.hex_d4.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_SkodaWeightStatement
import Definitions.hex_25.hex_10.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_WeightedIntegralEqLintegral
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.H
open MeasureTheory ReciprocityTheory.L2DbarEstimates
open scoped ENNReal InnerProductSpace
theorem solution {M : Type*} [MeasurableSpace M] {ψ : M → ℝ} (hψ : Measurable ψ) :
    Measurable (fun x => ENNReal.ofReal (Real.exp (-ψ x))) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ENNReal.ofReal; try unfold Real.exp; first | fun_prop | continuity | measurability | simp_all | aesop)

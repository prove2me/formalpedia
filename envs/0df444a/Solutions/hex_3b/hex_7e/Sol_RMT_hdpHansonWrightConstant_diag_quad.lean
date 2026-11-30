-- Prove2me | solution 1 for RMT.hdpHansonWrightConstant_diag_quad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:29:29.097677+00:00
-- url     : https://prove2.me/submissions/35bcee37-9c78-4021-a2c5-a553d4029c7b

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution :
    8 * exp 1 ^ 3 ≤ hdpHansonWrightConstant := by
  unfold hdpHansonWrightConstant
  have hexp_le_eight : exp 1 ≤ 8 := by
    nlinarith [exp_one_lt_three.le]
  have hmul := mul_le_mul_of_nonneg_left hexp_le_eight
    (by positivity : 0 ≤ 8 * exp 1 ^ 2)
  nlinarith
end RMT

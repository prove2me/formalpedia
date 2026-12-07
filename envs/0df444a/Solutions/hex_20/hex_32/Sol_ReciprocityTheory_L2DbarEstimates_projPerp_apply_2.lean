-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.projPerp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:42:11.674688+00:00
-- url     : https://prove2.me/submissions/3e189090-dc4d-4393-a2c5-1208e9f0052f

import Mathlib
import Definitions.hex_89.hex_f5.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_Matrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
variable {p : ℕ}
theorem solution (g : Fin p → ℂ) (i l : Fin p) :
    projPerp g i l = (if i = l then 1 else 0) - ((sqNorm g : ℝ) : ℂ)⁻¹ * (g i * conj (g l)) := by 
  rfl

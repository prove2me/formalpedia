-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.continuous_eval_torus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:53:21.347969+00:00
-- url     : https://prove2.me/submissions/674e4fe3-86bf-46cc-a021-414392c85b29

import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_06.hex_a7.Def_ReciprocityTheory_SemistableReduction_TorusMeanA
import Definitions.hex_9a.hex_64.Def_ReciprocityTheory_SemistableReduction_TorusMeanB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Real Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution (f : MvPolynomial ι ℂ) :
    Continuous fun θ : ι → ℝ => MvPolynomial.eval (torusPoint θ) f := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)

-- Prove2me | solution 2 for Formalism.GradedWeylDivisibility.leadj_star_ratCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:55.292195+00:00
-- url     : https://prove2.me/submissions/ba43d06e-d50e-4b6a-9aba-159ecb2bd949

import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_09.hex_bc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.REAL
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
theorem solution (q : ℚ) : star ((q : ℂ)) = (q : ℂ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

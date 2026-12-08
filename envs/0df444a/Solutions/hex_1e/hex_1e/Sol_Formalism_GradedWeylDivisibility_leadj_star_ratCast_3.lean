-- Prove2me | solution 3 for Formalism.GradedWeylDivisibility.leadj_star_ratCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:41.867293+00:00
-- url     : https://prove2.me/submissions/eb15bf3d-058e-4591-916f-cfed777ee258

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop

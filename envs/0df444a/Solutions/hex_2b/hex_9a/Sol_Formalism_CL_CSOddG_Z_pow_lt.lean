-- Prove2me | solution 1 for Formalism.CL.CSOddG.Z_pow_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:29:15.146051+00:00
-- url     : https://prove2.me/submissions/737ece4d-6eda-4be3-9edd-276ce57774ea

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Theorems.hex_3c.hex_ee.Thm_Formalism_CL_CSOddG_Z_deg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSOddG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSOddG
theorem _root_.solution (g r n : ℕ) (h : n < r) : ((U p g - 1) ^ n).coeff (p ^ g * r) = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (Z_deg g))) ?_
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_pos_left h (pow_pos hp.1.pos g)
end Formalism.CL.CSOddG

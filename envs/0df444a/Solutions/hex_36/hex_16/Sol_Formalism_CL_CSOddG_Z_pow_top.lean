-- Prove2me | solution 1 for Formalism.CL.CSOddG.Z_pow_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:18:52.413495+00:00
-- url     : https://prove2.me/submissions/8412101c-4354-4aae-9762-7c965a56b808

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Theorems.hex_07.hex_92.Thm_Formalism_CL_CSOddG_U_deg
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
theorem _root_.solution (g r : ℕ) : ((U p g - 1) ^ r).coeff (p ^ g * r) = ((p : ℚ_[p])⁻¹) ^ r := by
  rw [mul_comm, Polynomial.coeff_pow_of_natDegree_le (Z_deg g), Polynomial.coeff_sub,
    (U_deg g).2, Polynomial.coeff_one, if_neg (pow_ne_zero _ hp.1.ne_zero), sub_zero]
end Formalism.CL.CSOddG

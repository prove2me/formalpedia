-- Prove2me | solution 1 for Formalism.CL.CSOddG.Z_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:18:56.031401+00:00
-- url     : https://prove2.me/submissions/6a4341c2-23bb-4615-8978-fdb1f186788d

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Theorems.hex_07.hex_92.Thm_Formalism_CL_CSOddG_U_deg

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
theorem _root_.solution (g : ℕ) : (U p g - 1).natDegree ≤ p ^ g :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (U_deg g).1 (by simp))
end Formalism.CL.CSOddG

-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.stmt2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:19:53.973316+00:00
-- url     : https://prove2.me/submissions/d73ed8bf-1e3c-4470-9e65-79bb59f4f6e0

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_69.hex_86.Thm_Formalism_MainNotions_ThetaNormsAndLinks_QPack_htb_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) : HodgeTateFromSandwich D X :=
  fun h => ⟨fun d i y => (h.1 d i y).elim fun Q => Q.htb_at, fun N i y => (h.2 N i y).elim fun Q => Q.htb_at⟩
end Formalism.MainNotions.ThetaNormsAndLinks

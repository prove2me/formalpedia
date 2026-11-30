-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.offTypePrime_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:59:56.303448+00:00
-- url     : https://prove2.me/submissions/b1b16b6f-d110-4115-a458-d134293b4b22

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks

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
variable (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution {Xd : DivX D} (O : PDVN.ONObj D nch Xd) (h5 : GGEveryPlace D nch) (h6 : ShareEveryPlace D nch) (h6b : ShareRankEveryPlace D nch)
    (hL : LinkLatticesEveryPlace D O.X) (hL' : LinkLatticesEveryPlace D O.X') : PDVN.OffTypePrimeConditions O :=
  fun w _ _ => ⟨h5 w, h6 w, h6b w, fun _ => hL w, fun _ => hL' w⟩
end Formalism.MainNotions.ThetaNormsAndLinks

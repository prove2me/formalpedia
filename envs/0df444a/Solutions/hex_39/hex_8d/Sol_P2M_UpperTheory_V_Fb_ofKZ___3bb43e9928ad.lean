-- Prove2me | solution 1 for P2M_UpperTheory_V_Fb_ofKZ___3bb43e9928ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:33:28.277322+00:00
-- url     : https://prove2.me/submissions/3c781a6b-db31-4efb-a918-054bf0337afe

import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Theorems.hex_da.hex_5c.Thm_P2M_UpperTheory_V_Fb_uTR___e2663dd5bee2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Fb
theorem _root_.solution (X : TR.Lie E a) (ψ : smoothKZ E a) :
    ofKZ E a ((gkModule E a).ρ (lieEq E a X) ψ) = TR.lie E a X (ofKZ E a ψ) := by
  rw [← uTR_ι]
  rfl
end UpperTheory.V.Fb

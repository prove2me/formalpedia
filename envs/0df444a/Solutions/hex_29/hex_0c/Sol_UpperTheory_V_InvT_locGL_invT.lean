-- Prove2me | solution 1 for UpperTheory.V.InvT.locGL_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:36.662191+00:00
-- url     : https://prove2.me/submissions/d1974645-0c4f-4b38-bc88-2e5ab1163709

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Theorems.hex_24.hex_ad.Thm_UpperTheory_V_InvT_cornerGL_invT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.InvT
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace UpperTheory.V.InvT
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (g : GL (Fin a) (w.adicCompletion E)) :
    locGL E a w (invT a _ g) = invT a (Af E) (locGL E a w g) := cornerGL_invT _ g
end UpperTheory.V.InvT

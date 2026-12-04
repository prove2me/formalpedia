-- Prove2me | solution 1 for UpperTheory.V.InvT.ratGL_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:16:02.223559+00:00
-- url     : https://prove2.me/submissions/00a26719-70e1-4282-bb27-5d92106e41dd

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Theorems.hex_d1.hex_d5.Thm_UpperTheory_V_InvT_map_invT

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
theorem _root_.solution (γ : GL (Fin a) E) : ratGL E a (invT a E γ) = invT a (Ad E) (ratGL E a γ) := map_invT _ γ
end UpperTheory.V.InvT

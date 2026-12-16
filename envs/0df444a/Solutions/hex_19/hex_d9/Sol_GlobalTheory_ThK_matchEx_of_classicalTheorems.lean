-- Prove2me | solution 1 for GlobalTheory.ThK.matchEx_of_classicalTheorems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:25:02.139389+00:00
-- url     : https://prove2.me/submissions/f412f6dc-53e8-43fd-b8bc-5a9a83925c74

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExists
import Theorems.hex_62.hex_1d.Thm_GlobalTheory_ThK_Partner_partner_of_big
import Theorems.hex_67.hex_d8.Thm_GlobalTheory_ThK_Partner_partner_of_small
import Theorems.hex_67.hex_1b.Thm_GlobalTheory_ThK_Partner_match_of_polMatch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK
namespace GlobalTheory.ThK
theorem _root_.solution (hK : KP) : MatchEx := by
  intro F E _ _ _ _ _ σ B a a' G X om om' R Rf hM
  exact ⟨fun Φ hΦ => Partner.partner_of_big hK hM hΦ, fun Φ' hΦ' => Partner.partner_of_small hM hΦ',
    fun Φ Φ' hS h => Partner.match_of_polMatch hM hS h⟩
end GlobalTheory.ThK

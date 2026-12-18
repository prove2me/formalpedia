-- Prove2me | solution 1 for GlobalTheory.deRhamVectorExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T04:00:10.55715+00:00
-- url     : https://prove2.me/submissions/4e8db1dd-034c-4df3-a12b-5d87214aea01

import Mathlib
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Definitions.hex_5b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamVectorExtensionIsoOfHodgeDeRhamStatement
import Definitions.hex_3e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeRhamLocallyFreeHodgeDegeneratesStatement
import Definitions.hex_73.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamVectorExtension
import Theorems.hex_01.hex_1d.Thm_GlobalTheory_T_abelianScheme_deRham_locallyFree_hodgeDegenerates
import Theorems.hex_67.hex_d9.Thm_GlobalTheory_T_deRhamVectorExtensionIso_of_hodgeDeRham


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.DeRhamVectorExtension :=
  GlobalTheory.T.deRhamVectorExtensionIso_of_hodgeDeRham GlobalTheory.T.abelianScheme_deRham_locallyFree_hodgeDegenerates
end GlobalTheory

-- Prove2me | solution 1 for UpperTheory.Lit.potentialGoodReduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:00:41.574502+00:00
-- url     : https://prove2.me/submissions/c3bdd116-971b-4d1b-b2d0-aee61fee5371

import Mathlib
import Definitions.hex_84.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_NeronOggShafarevich
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_CMGood
import Definitions.hex_5e.hex_ac.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_SerreTate
import Theorems.hex_84.hex_8b.Thm_UpperTheory_Lit_neronOggShafarevich
import Theorems.hex_48.hex_80.Thm_GlobalTheory_potentialGoodReduction_of_neronOggShafarevich
import Theorems.hex_91.hex_53.Thm_UpperTheory_Lit_Nos_Nos_neronOggShafarevich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit
namespace UpperTheory.Lit
theorem _root_.solution : GlobalTheory.Published.PotentialGoodReductionSt :=
  GlobalTheory.potentialGoodReduction_of_neronOggShafarevich neronOggShafarevich
end UpperTheory.Lit

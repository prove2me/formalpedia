-- Prove2me | solution 1 for PositivityTheory.KCo.so_coinvariants_of_bernstein
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:20:39.149478+00:00
-- url     : https://prove2.me/submissions/bdb8621e-a8ab-4f28-a539-333e07a78364

import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_e1.hex_11.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_FullOfSoLoc
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Theorems.hex_31.hex_41.Thm_PositivityTheory_KCo_dictionary_statement
import Theorems.hex_14.hex_3b.Thm_PositivityTheory_KCo_soCoinv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KCo
namespace PositivityTheory.KCo
theorem _root_.solution (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (hK : GlobalTheory.ThK.KFin) : PositivityTheory.ThKF.SoCoinv :=
  soCoinv_of hB dictionary_statement hK
end PositivityTheory.KCo

-- Prove2me | solution 1 for PositivityTheory.KCo.dictionary_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:44.590677+00:00
-- url     : https://prove2.me/submissions/fe531f30-facb-4612-9978-645a2993bc6c

import Definitions.hex_df.hex_4b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_LmOfLinBar
import Definitions.hex_62.hex_3e.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Theorems.hex_5d.hex_b8.Thm_PositivityTheory_KCo_dictionary_extended
import Theorems.hex_91.hex_d4.Thm_PositivityTheory_KCo_dictSt_of
import Theorems.hex_37.hex_e7.Thm_PositivityTheory_KCo_section_statement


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
theorem _root_.solution : DictSt := dictSt_of dictionary_extended section_statement
end PositivityTheory.KCo

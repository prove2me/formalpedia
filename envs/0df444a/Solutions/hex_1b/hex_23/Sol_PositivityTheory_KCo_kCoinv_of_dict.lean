-- Prove2me | solution 1 for PositivityTheory.KCo.kCoinv_of_dict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:36:46.308475+00:00
-- url     : https://prove2.me/submissions/91715ba9-1d60-4a84-b10a-aaf2f8f2da0e

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_67.hex_b1.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsExtZ
import Definitions.hex_b2.hex_99.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Definitions.hex_d5.hex_e7.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSplit
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Theorems.hex_6d.hex_81.Thm_PositivityTheory_KCo_good_split_of_cm
import Theorems.hex_9d.hex_28.Thm_PositivityTheory_KCo_irrSt_of
import Theorems.hex_30.hex_c4.Thm_PositivityTheory_KCo_kCoinv_of
import Theorems.hex_fe.hex_dc.Thm_PositivityTheory_KCo_nu_statement
import Theorems.hex_7b.hex_6c.Thm_PositivityTheory_KCo_so_statement
import Theorems.hex_ec.hex_5a.Thm_PositivityTheory_KCo_surjectivity_statement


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
theorem _root_.solution (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (hD : DictSt) : GlobalTheory.ThK.KCoinv :=
  kCoinv_of surjectivity_statement (irrSt_of hB) hD nu_statement so_statement good_split_of_cm
end PositivityTheory.KCo

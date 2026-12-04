-- Prove2me | solution 1 for GlobalTheory.T.local_global_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:28:42.760987+00:00
-- url     : https://prove2.me/submissions/8c4362bc-2df5-47c8-8c30-9b5bcef5403c

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGlobalDictionary
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_06.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGlobalDictionaryStatement
import Theorems.hex_4a.hex_62.Thm_GlobalTheory_CompanionTheory_EisDict_dict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgEis.Dict := by
  first | exact @GlobalTheory.CompanionTheory.EisDict.dict | exact GlobalTheory.CompanionTheory.EisDict.dict | (intros; apply GlobalTheory.CompanionTheory.EisDict.dict <;> assumption)
end _root_.GlobalTheory.T

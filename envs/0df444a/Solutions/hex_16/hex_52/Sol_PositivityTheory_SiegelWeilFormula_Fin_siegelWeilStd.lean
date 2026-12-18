-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Fin.siegelWeilStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T10:51:35.168481+00:00
-- url     : https://prove2.me/submissions/4ef3143b-2d83-416a-a3a2-61c1ca8ec641

import Definitions.hex_58.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilStandard_SiegelWeilStdOfCt
import Definitions.hex_91.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_CtSplitOf
import Definitions.hex_0d.hex_a0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilStandard_SiegelWeilStd
import Theorems.hex_1e.hex_14.Thm_PositivityTheory_SiegelWeilFormula_Act_ctSplit_of
import Theorems.hex_7a.hex_81.Thm_PositivityTheory_SiegelWeilFormula_Fin_siegelWeilStd_of_ct
import Theorems.hex_69.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_kfour_auxEx
import Theorems.hex_7a.hex_27.Thm_PositivityTheory_SiegelWeilFormula_kfour_coefEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Fin
namespace PositivityTheory.SiegelWeilFormula.Fin
theorem _root_.solution : SiegelWeilStd := siegelWeilStd_of_ct (Act.ctSplit_of kfour.auxEx kfour.coefEx)
end PositivityTheory.SiegelWeilFormula.Fin

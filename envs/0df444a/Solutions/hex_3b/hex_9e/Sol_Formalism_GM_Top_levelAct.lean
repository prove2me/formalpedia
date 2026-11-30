-- Prove2me | solution 1 for Formalism.GM.Top.levelAct
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T23:00:11.344809+00:00
-- url     : https://prove2.me/submissions/cbfcc0c0-0cb9-416d-a80d-8884f999bcbc

import Definitions.hex_16.hex_92.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LevelSum
import Definitions.hex_df.hex_bf.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LevelAct
import Definitions.hex_41.hex_8c.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeInto
import Definitions.hex_96.hex_0e.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeBij
import Definitions.hex_1f.hex_2f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeY
import Definitions.hex_2d.hex_b9.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LevelDecomp
import Definitions.hex_62.hex_ff.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_PhiInt
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
import Definitions.hex_6a.hex_29.Def_Formalism_MahlerMeasure_LevelConst
import Definitions.hex_de.hex_c1.Def_Formalism_MahlerMeasure_FinalM
import Theorems.hex_a1.hex_88.Thm_Formalism_GM_alternatingChooseSum
import Theorems.hex_37.hex_56.Thm_Formalism_GM_levelAct_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.Top
open Formalism.GM
namespace Formalism.GM.Top
theorem _root_.solution : LevelAct := levelAct_of alternatingChooseSum
end Formalism.GM.Top

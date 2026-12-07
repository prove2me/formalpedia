-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.ptFB_of_start
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:53:22.93158+00:00
-- url     : https://prove2.me/submissions/81532555-45c5-4abb-b74f-238c8c180c6e

import Definitions.hex_2b.hex_fd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePTyp
import Definitions.hex_7f.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllOps
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
import Theorems.hex_db.hex_00.Thm_Formalism_L2_FormalSeriesBounds_ptEx_of_start
import Theorems.hex_be.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_indSt_holds
import Theorems.hex_e9.hex_c7.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
variable {C : Type} [Field C]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hS : AllStartFBSt) (hAct : OActTySt) (hLim : LimTySt) (hStab : HStabFBSt) : PTFBSt :=
  ptFB_of_act (ptEx_of_start hS) hAct hLim indSt_holds hStab
end Formalism.L2.FormalSeriesBounds

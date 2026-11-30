-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKey.projFB_of_eig_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:24:49.287425+00:00
-- url     : https://prove2.me/submissions/8efe639c-054d-4152-9ded-03a2c2965816

import Definitions.hex_9f.hex_61.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyGlue
import Definitions.hex_ef.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDelta
import Definitions.hex_cd.hex_9e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePSplitLA
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTop
import Theorems.hex_74.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_keyDelta_holds
import Theorems.hex_c1.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_key_of
import Theorems.hex_ae.hex_60.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLie_projLie_of
import Theorems.hex_31.hex_8a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_projFB_of_lie
import Theorems.hex_ab.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_RowTiePSplit_split_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
namespace Formalism.L2.FormalSeriesBounds.RowTiePKey
theorem _root_.solution (hE : KeyEigSt) (hR : KeyResSt) : ProjFBSt :=
  RowTiePProj.projFB_of_lie (RowTiePLie.projLie_of (key_of hE hR keyDelta_holds) RowTiePSplit.split_holds)
end Formalism.L2.FormalSeriesBounds.RowTiePKey

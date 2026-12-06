-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.noLinSelf_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:45:50.922751+00:00
-- url     : https://prove2.me/submissions/9c703023-5358-4df0-a093-c45afab81b3f

import Definitions.hex_3c.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfCore
import Definitions.hex_1c.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_MmOfUnitMul
import Definitions.hex_ba.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLieSelf
import Definitions.hex_9a.hex_dc.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfOfProjection
import Theorems.hex_c3.hex_b6.Thm_Formalism_L2_FormalSeriesBounds_noLin_self
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
theorem solution (hAdj : ALinAdjSt) (hPL : ProjLieSelfSt) : NoLinSelfSt := by
  exact fun _ _ _ _ _ _ _ _ Y _ _ _ _ p g a0 u0 hu0 heig hV1 hc0 => noLin_self hAdj hPL Y p g a0 u0 hu0 heig hV1 hc0

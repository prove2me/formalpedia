-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.rank_maximal_self_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:56:50.865641+00:00
-- url     : https://prove2.me/submissions/216c7780-fdbc-4e8b-865e-fe1e6d406f2e

import Definitions.hex_9a.hex_dc.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfOfProjection
import Definitions.hex_60.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_LinearPartUnitFrobenius
import Definitions.hex_1d.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
import Definitions.hex_aa.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_FunEqCoreHolds
import Definitions.hex_41.hex_04.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEig2
import Definitions.hex_24.hex_62.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfUnconditional
import Theorems.hex_5e.hex_76.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_keyEig_holds
import Theorems.hex_7c.hex_b5.Thm_Formalism_L2_FormalSeriesBounds_aLinAdj_holds
import Theorems.hex_91.hex_52.Thm_Formalism_L2_FormalSeriesBounds_curve_linear_term_unconditional
import Theorems.hex_c4.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_first_vanishing_core
import Theorems.hex_86.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_funEqCore_holds
import Theorems.hex_78.hex_50.Thm_Formalism_L2_FormalSeriesBounds_rank_maximal_self_of_eigen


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
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : RankMaximalSelfOfNondegenerate :=
  rank_maximal_self_of_eigen first_vanishing_core funEqCore_holds curve_linear_term_unconditional aLinAdj_holds RowTiePKey.keyEig_holds
end Formalism.L2.FormalSeriesBounds

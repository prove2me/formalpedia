-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FlagModelJoinRight.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:45:56.928479+00:00
-- url     : https://prove2.me/submissions/ebe36ecb-8714-428e-884b-495d6625de7a

import Mathlib
import Definitions.hex_b5.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ExSubAlt
import Definitions.hex_65.hex_f3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSJoinright
import Definitions.hex_a5.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PairNumberPullbackStatement
import Definitions.hex_fb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagModelJoinRight
import Theorems.hex_4a.hex_3d.Thm_GlobalTheory_T_pair_number_pullback
import Theorems.hex_d7.hex_a9.Thm_PositivityTheory_Xgn_A_s_joinright_of_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagModelJoinRight
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagModelJoinRight
theorem _root_.solution : GroundTheory.Heights₂.Heights.NumbersDVR.FlagModelJoinRightAlt.Statement :=
  PositivityTheory.Xgn.A_s_joinright.of_pullback GlobalTheory.T.pair_number_pullback
end GlobalTheory.CompanionTheory.Ar.Num.FlagModelJoinRight

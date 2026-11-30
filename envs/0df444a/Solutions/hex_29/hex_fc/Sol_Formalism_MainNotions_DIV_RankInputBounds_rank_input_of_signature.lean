-- Prove2me | solution 1 for Formalism.MainNotions.DIV.RankInputBounds.rank_input_of_signature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:17.271225+00:00
-- url     : https://prove2.me/submissions/84d29301-817f-4bc4-8070-8e7e5663b90d

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_95.hex_ba.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputOfDualBound
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Theorems.hex_ab.hex_e7.Thm_Formalism_MainNotions_DIV_RankInputBounds_dPle_of_sig
import Theorems.hex_06.hex_b4.Thm_Formalism_MainNotions_DIV_CutRk_rank_input_of_dual_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.RankInputBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
namespace Formalism.MainNotions.DIV.RankInputBounds
theorem _root_.solution (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
    (h : ∀ d, min (X.P6.jj d) (X.P6.rk d - X.P6.jj d) ≤ D.R.m) (CRd : ℝ) (hC : 6 ≤ CRd) : ThetaNormsAndLinks.CharacterRankDiscriminant D X CRd :=
  Formalism.MainNotions.DIV.CutRk.rank_input_of_dual_bound D L P X (dPle_of_sig D X h) CRd hC
end Formalism.MainNotions.DIV.RankInputBounds

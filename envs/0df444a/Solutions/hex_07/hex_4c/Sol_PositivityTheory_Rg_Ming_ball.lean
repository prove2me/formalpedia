-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:49:42.611427+00:00
-- url     : https://prove2.me/submissions/bcdd2a5a-cd0a-4589-8aa4-c5283528e928

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_18.hex_52.Thm_PositivityTheory_Rg_Ming_BallA_ballM_eq_of_mem
import Theorems.hex_c8.hex_70.Thm_PositivityTheory_Rg_Ming_BallA_isOpen_ballM
import Theorems.hex_ba.hex_12.Thm_PositivityTheory_Rg_Ming_BallA_isCompact_ballM
import Theorems.hex_15.hex_c3.Thm_PositivityTheory_Rg_Ming_BallA_indicator_mem_SB
import Theorems.hex_62.hex_fb.Thm_PositivityTheory_Rg_Ming_BallA_KO_inv
import Theorems.hex_36.hex_b0.Thm_PositivityTheory_Rg_Ming_BallA_nhds_ball
import Theorems.hex_fe.hex_6d.Thm_PositivityTheory_Rg_Ming_BallA_decomp
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_SplitWeil_Model_indicator_mem_SB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming
open PositivityTheory.Rg.Ming.BallA
namespace PositivityTheory.Rg.Ming
theorem _root_.solution : BallSt := by
  intro k _ _ _ _ n r
  exact ⟨fun c x₀ => ⟨isOpen_ballM c x₀, isCompact_ballM c x₀, indicator_mem_SB c x₀,
    fun x hx => ballM_eq_of_mem hx, fun h hh g hg x => KO_inv hh hg⟩,
    fun x₀ U hU => nhds_ball x₀ hU, fun Ψ => decomp Ψ⟩
end PositivityTheory.Rg.Ming

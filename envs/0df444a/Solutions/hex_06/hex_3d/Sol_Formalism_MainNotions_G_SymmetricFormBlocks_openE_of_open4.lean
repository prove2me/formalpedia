-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.openE_of_open4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:51:21.943615+00:00
-- url     : https://prove2.me/submissions/daf9b9e9-2d45-438a-94a3-385f10b00545

import Definitions.hex_0c.hex_18.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOpenConditions
import Definitions.hex_5c.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationOverZpHolds
import Definitions.hex_3a.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundOfDualFamilies
import Definitions.hex_80.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestRankLProved
import Definitions.hex_2d.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_EpsilonBoundMConstant
import Definitions.hex_eb.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ThresholdsMonoNormalized
import Theorems.hex_2f.hex_2b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_thresholds_mono_normalized
import Theorems.hex_61.hex_2a.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_block_bound_of_dual_families
import Theorems.hex_e9.hex_d4.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_block_valuation_over_Zp_holds
import Theorems.hex_cc.hex_91.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restPlus_of
import Theorems.hex_56.hex_ed.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restRankL_proved
import Theorems.hex_75.hex_49.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restTM_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpen4E D) : RestOpenE D := by
  obtain ⟨CM, hCM, hTM⟩ := restTM_closed
  exact thresholds_mono_normalized (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc hC0 hY hD hb h1 h2 hP Ckap Cs =>
    ⟨CM, by linarith, fun X hA hH => by
      obtain ⟨a, b, c, d⟩ := hP Ckap Cs CM hCM X hA hH
      have hY0 : (0 : ℝ) < X.L.Y := by linarith [hH.1.1]
      exact ⟨block_bound_of_dual_families C0 CE1 CE2 X (block_valuation_over_Zp_holds C0 CE1 CE2 X (by linarith) h1 h2 hH) a,
        restPlus_of CM hY0 b (restRankL_proved C0 CE1 CE2 X) c,
        hTM D C0 CE1 CE2 CYb Cde Ck CD Cb Cc X hY hb hD hC0 h1 h2 hH, d⟩⟩) h
end Formalism.MainNotions.G.SymmetricFormBlocks

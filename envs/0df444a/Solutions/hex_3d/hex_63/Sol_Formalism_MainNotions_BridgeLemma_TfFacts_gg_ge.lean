-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.TfFacts.gg_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:35:30.095696+00:00
-- url     : https://prove2.me/submissions/09c70b3b-cd74-47f4-8509-26a43d64766d

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Theorems.hex_62.hex_4f.Thm_Formalism_MainNotions_BridgeLemma_five_le_k_real
import Theorems.hex_8c.hex_75.Thm_Formalism_MainNotions_BridgeLemma_one_le_scale_base_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass Formalism.MainNotions.S.Bridge
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cu C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
namespace TfFacts
theorem _root_.solution (F : TfFacts D large₂ C' Cl Cu C0) : (D.R.k : ℝ) ^ 2 ≤ gg D := by
  have hK := five_le_k_real D
  have hb := one_le_scale_base_alt large₂
  have h1 : (D.R.k : ℝ) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := by
    have h2 : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := by nlinarith
    have h3 : (1 : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := by linarith
    calc (D.R.k : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := h2
      _ = ((D.R.k : ℝ) * large₂.sc.b) ^ 1 := (pow_one _).symm
      _ ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := pow_le_pow_right₀ h3 (by norm_num)
  unfold gg
  rw [sq]
  exact mul_le_mul (le_trans h1 F.hg0) (le_trans h1 F.hg1) (by linarith) (by linarith [le_trans h1 F.hg0])
end TfFacts
end Formalism.MainNotions.BridgeLemma

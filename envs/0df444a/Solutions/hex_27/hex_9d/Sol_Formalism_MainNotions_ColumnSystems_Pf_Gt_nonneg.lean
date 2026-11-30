-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Gt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:39:24.698051+00:00
-- url     : https://prove2.me/submissions/33fffd15-ad04-4a3f-8c5b-2113a955e778

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Theorems.hex_ce.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_wdim_pos
import Theorems.hex_1f.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_inter_anti
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {s r : ℕ} (LLk : ChainLetters (2 * s + 1)) (B : ℕ) (t : Tgt s r) : 0 ≤ Gt LLk B t := by
  unfold Gt
  split_ifs with h
  · exact mul_nonneg (wdim_pos (inter_anti h.2.1)).le (Nat.cast_nonneg _)
  · exact le_rfl
end Formalism.MainNotions.ColumnSystems.Pf

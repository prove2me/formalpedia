-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TameGeneratorWindow.lJ_den_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:46:49.952592+00:00
-- url     : https://prove2.me/submissions/c9ebcc9c-c301-4a3a-9774-a169bfeefd44

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TameGeneratorWindow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TameGeneratorWindow
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.TameGeneratorWindow
theorem _root_.solution {D : D7} (L : SizeData₂ D) :
    0 < (D.R.k : ℝ) * ((D.R.m : ℝ) + (D.R.t : ℝ)) * Real.log (3 * hWidth L) := by
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hk : ((D.R.m + 3 : ℕ) : ℝ) ≤ D.R.k := by exact_mod_cast D.R.m_add_three_le_k
  push_cast at hk
  have ht : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have hb : 0 < L.sc.b := Real.exp_pos _
  have h1 : 1 < 3 * hWidth L := by
    unfold hWidth
    have := L.Sc_pos
    have := L.etaSz_pos
    linarith
  exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.log_pos h1)
end GlobalTheory.IndefiniteRowSideFullHecke.TameGeneratorWindow

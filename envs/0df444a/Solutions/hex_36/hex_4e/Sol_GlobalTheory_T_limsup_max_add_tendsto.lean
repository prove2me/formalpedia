-- Prove2me | solution 1 for GlobalTheory.T.limsup_max_add_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:31:16.688927+00:00
-- url     : https://prove2.me/submissions/5a01812f-114d-41bf-825b-d9f741b417dd

import Mathlib
import Definitions.hex_13.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimsupMaxAddTendsto
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_23.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimsupMaxAddTendstoStatement
import Theorems.hex_63.hex_58.Thm_GlobalTheory_limsup_max_add_tendsto_eq_toReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (α : Type) (l : Filter α) [l.NeBot] (c f : α → ℝ) (c₀ κ M : ℝ), Filter.Tendsto c l (nhds c₀) → (∀ᶠ t in l, f t ≤ M) → Filter.limsup (fun t => max (c t + f t) (-κ)) l = (max ((c₀ : EReal) + Filter.limsup (fun t => (f t : EReal)) l) ((-κ : ℝ) : EReal)).toReal := by
  first | exact @GlobalTheory.limsup_max_add_tendsto_eq_toReal | exact GlobalTheory.limsup_max_add_tendsto_eq_toReal | (intros; apply GlobalTheory.limsup_max_add_tendsto_eq_toReal <;> assumption)
end _root_.GlobalTheory.T

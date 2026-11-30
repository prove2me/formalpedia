-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKey.mm_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:40:20.418217+00:00
-- url     : https://prove2.me/submissions/3cf8b6ad-1202-49cc-a810-fcbab199710d

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_ef.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open RowTiePE0
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.RowTiePKey
theorem _root_.solution {a : C} (h : V.MM a) : ∃ r : ℝ, 0 < r ∧ V.Ge r a := by
  unfold VF.MM at h
  unfold VF.Ge
  cases hva : V.v a with
  | top => exact ⟨1, one_pos, le_top⟩
  | coe x =>
    rw [hva] at h
    exact ⟨x, by exact_mod_cast h, le_rfl⟩
end Formalism.L2.FormalSeriesBounds.RowTiePKey

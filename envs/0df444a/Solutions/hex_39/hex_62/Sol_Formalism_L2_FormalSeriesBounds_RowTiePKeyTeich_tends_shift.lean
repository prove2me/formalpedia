-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich.tends_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:46:21.214142+00:00
-- url     : https://prove2.me/submissions/40e2cf88-2451-4a38-b362-37b412c8467a

import Definitions.hex_81.hex_34.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeichDef
import Definitions.hex_d2.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeich2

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
open Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich
open RowTiePKey RowTiePE0
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich
theorem _root_.solution {s : ℕ → C} {x : C} (h : Tends V s x) : Tends V (fun k => s (k + 1)) x := by
  unfold Tends at h ⊢
  intro w
  obtain ⟨n0, hn0⟩ := h w
  exact ⟨n0, fun k hk => hn0 (k + 1) (by omega)⟩
end Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich

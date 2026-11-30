-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.mm_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:20:58.016256+00:00
-- url     : https://prove2.me/submissions/88d59e1f-eca1-4e75-afb6-746a150f0a3a

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution {δ : ℝ} (hδ : 0 < δ) {a : C} (h : V.Ge δ a) : V.MM a := by
  unfold VF.MM
  unfold VF.Ge at h
  exact lt_of_lt_of_le (by exact_mod_cast hδ) h
end Formalism.L2.FormalSeriesBounds.IndAr

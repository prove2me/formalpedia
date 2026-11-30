-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.Bdd.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:14:58.31721+00:00
-- url     : https://prove2.me/submissions/3cd56f43-95ba-4e5b-9484-162c82f58a93

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {Q X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.Eis.Conv
namespace Bdd
theorem _root_.solution {f : Q → X} (h : Bdd f) {Q' : Type} (r : Q' → Q) : Bdd fun q => f (r q) :=
  let ⟨K, hK, h⟩ := h; ⟨K, hK, fun _ => h _⟩
end Bdd
end GlobalTheory.Eis.Conv

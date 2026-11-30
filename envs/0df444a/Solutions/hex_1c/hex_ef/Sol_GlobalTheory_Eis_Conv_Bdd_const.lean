-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.Bdd.const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:15:44.687261+00:00
-- url     : https://prove2.me/submissions/350a7c3f-05d2-4be9-ac30-f2ae066bcaf0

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
theorem _root_.solution (x : X) : Bdd fun _ : Q => x := ⟨{x}, isCompact_singleton, fun _ => rfl⟩
end Bdd
end GlobalTheory.Eis.Conv

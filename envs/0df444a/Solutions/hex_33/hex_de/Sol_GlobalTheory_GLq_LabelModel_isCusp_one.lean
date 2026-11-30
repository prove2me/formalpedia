-- Prove2me | solution 1 for GlobalTheory.GLq.LabelModel.isCusp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:08:56.284048+00:00
-- url     : https://prove2.me/submissions/de2dada3-70ab-4b54-994d-177c88f45a3a

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelModel
variable (g : ℕ) [hg : Fact g.Prime]
namespace GlobalTheory.GLq.LabelModel
theorem _root_.solution (χ : Gn g 1 → ℂ) : IsCusp χ ↔ IsIrr χ :=
  ⟨fun h => h.2.1, fun h => ⟨one_pos, h, fun a h1 h2 => by omega⟩⟩
end GlobalTheory.GLq.LabelModel

-- Prove2me | solution 1 for GlobalTheory.AlmostEt.valuation_natCast_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:59.856403+00:00
-- url     : https://prove2.me/submissions/c9c89ab8-020b-47ef-9777-6040547c4054

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_0f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationAddPowSubLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlmostEt
open scoped NNReal
namespace GlobalTheory.AlmostEt
theorem _root_.solution {L : Type} [Field L] (v : Valuation L ℝ≥0) (n : ℕ) :
    v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))
end GlobalTheory.AlmostEt

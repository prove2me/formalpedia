-- Prove2me | Definitions.hex_58.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsProjBot
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsProjBot
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T04:57:07.90843+00:00
-- url     : https://prove2.me/theorems/58d454ca-e71c-50c2-b96d-baf651962362
-- title:
--   Is Proj Bot
-- statement:
--   Definitions and structural lemmas for Is Proj Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsProjBot.lean

import Mathlib
import Definitions.hex_22.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsHermPairSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColumnForm
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def IsProj {X : Type} [AddCommGroup X] (u : Representation ℂ (Multiplicative X) V) (L : AddSubgroup X) (χ : L → ℂ)
    (E : Module.End ℂ V) : Prop :=
  IsAvg u L χ E ∧ ∀ y, (∀ x : L, u (Multiplicative.ofAdd (x : X)) y = χ x • y) → E y = y
end GlobalTheory.ColumnForm
end



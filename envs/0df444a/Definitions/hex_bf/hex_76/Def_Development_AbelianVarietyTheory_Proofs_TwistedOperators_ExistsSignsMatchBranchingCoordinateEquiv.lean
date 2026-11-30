-- Prove2me | Definitions.hex_bf.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSignsMatchBranchingCoordinateEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSignsMatchBranchingCoordinateEquiv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:13:35.264741+00:00
-- url     : https://prove2.me/theorems/bf767ca0-6d55-5c06-9995-b392edd12c7f
-- title:
--   Exists Signs Match Branching Coordinate Equiv
-- statement:
--   Definitions and structural lemmas for Exists Signs Match Branching Coordinate Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSignsMatchBranchingCoordinateEquiv.lean

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.SepReal
def optSumLeft (α β : Type) : Option (α ⊕ β) ≃ Option α ⊕ β where
  toFun
    | none => Sum.inl none
    | some (Sum.inl a) => Sum.inl (some a)
    | some (Sum.inr b) => Sum.inr b
  invFun
    | Sum.inl none => none
    | Sum.inl (some a) => some (Sum.inl a)
    | Sum.inr b => some (Sum.inr b)
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl
end GlobalTheory.SepReal



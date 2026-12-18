-- Prove2me | Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T10:10:56.95862+00:00
-- url     : https://prove2.me/theorems/0ba69401-250a-52eb-b57a-739521f2adeb
-- title:
--   Norm Nat Cast Le One
-- statement:
--   Definitions and structural lemmas for Norm Nat Cast Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLeOne.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual
open scoped Matrix
namespace GlobalTheory.SmallMat
variable {l : ℕ} [Fact l.Prime]
def Sm (ε : ℝ) (M : Matrix (Fin 2) (Fin 2) (Qbar l)) : Prop := ∀ i j, ‖M i j‖ ≤ ε
end GlobalTheory.SmallMat
end



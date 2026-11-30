-- Prove2me | Definitions.hex_94.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerPadicCompletionMapEvalDependsOnLevel
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerPadicCompletionMapEvalDependsOnLevel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:14.581013+00:00
-- url     : https://prove2.me/theorems/942a1548-2c06-4cb7-a846-313a6450eb28
-- title:
--   Tower Padic Completion Map Eval Depends On Level
-- statement:
--   Definitions and structural lemmas for Tower Padic Completion Map Eval Depends On Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerPadicCompletionMapEvalDependsOnLevel.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
namespace GlobalTheory.KZ.LevelRed
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
noncomputable abbrev bc (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (φ : X.K ≃+* X.K) : X.Kl l →ₗ[ℤ_[l]] X.Kl l :=
  LinearMap.baseChange ℤ_[l] (AddMonoidHom.toIntLinearMap (MonoidHom.toAdditive (Units.map φ.toMonoidHom)))
end GlobalTheory.KZ.LevelRed
namespace GlobalTheory.KZ
end GlobalTheory.KZ



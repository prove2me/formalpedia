-- Prove2me | Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:31:29.025066+00:00
-- url     : https://prove2.me/theorems/d2b3ef18-de1a-45d4-b7d2-1611456b8172
-- title:
--   Artin Schreier Cocycle Root
-- statement:
--   Definitions and structural lemmas for Artin Schreier Cocycle Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinSchreierCocycleRoot.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
namespace GlobalTheory.Shin.PrimOrth
section Key
variable {F : Type} [Field F]
def headSub (a n : ℕ) : Submodule F (Fin n → F) where
  carrier := {v | ∀ i : Fin n, a ≤ (i : ℕ) → v i = 0}
  add_mem' := by
    intro v w hv hw i hi
    simp [hv i hi, hw i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by
    intro c v hv i hi
    simp [hv i hi]
def InParM (a : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, (j : ℕ) < a → a ≤ (i : ℕ) → M i j = 0
end Key
end GlobalTheory.Shin.PrimOrth
namespace GlobalTheory.Shin.PrimOrth
end GlobalTheory.Shin.PrimOrth



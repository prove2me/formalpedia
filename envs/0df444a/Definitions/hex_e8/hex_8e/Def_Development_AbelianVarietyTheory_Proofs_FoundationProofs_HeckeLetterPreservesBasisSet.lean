-- Prove2me | Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T17:06:00.393699+00:00
-- url     : https://prove2.me/theorems/e88ebcf6-5189-5219-bfdd-39f83f0735f4
-- title:
--   Hecke Letter Preserves Basis Set
-- statement:
--   Definitions and structural lemmas for Hecke Letter Preserves Basis Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeLetterPreservesBasisSet.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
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
noncomputable section
namespace GlobalTheory.KZ.StabHecke
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
def PP (N l : ℕ) (m : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (N : ℤ) ∣ m 0 0 - 1 ∧ (N : ℤ) ∣ m 1 0 ∧ (l : ℤ) ∣ m 1 0 ∧ IsCoprime (m 0 0) (l : ℤ)
def repT (q : ℕ) (σ : SL(2, ℤ)) : Option (Fin q) → Matrix (Fin 2) (Fin 2) ℤ
  | none => (σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1]
  | some j => !![1, ((j : ℕ) : ℤ); 0, (q : ℤ)]
def repU (l : ℕ) (j : Fin l) : Matrix (Fin 2) (Fin 2) ℤ := !![1, ((j : ℕ) : ℤ); 0, (l : ℤ)]
variable {l : ℕ}
end GlobalTheory.KZ.StabHecke
namespace GlobalTheory.KZ
end GlobalTheory.KZ



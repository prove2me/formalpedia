-- Prove2me | Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:46:46.241511+00:00
-- url     : https://prove2.me/theorems/37d0df7d-d562-4072-a3ec-bc13c1526100
-- title:
--   Hf Mul Vec Mul Vec
-- statement:
--   Definitions and structural lemmas for Hf Mul Vec Mul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)
def hf (v w : Fin n → R) : R := v ⬝ᵥ (J *ᵥ fun i => c (w i))
def eich (x : Fin n → R) (ι : Matrix (Fin n) (Fin m) R) (a : R) (v : Fin m → R) : Matrix (Fin n) (Fin n) R :=
  1 + Matrix.vecMulVec ((a + c a) • x + ι *ᵥ v) (J *ᵥ fun i => c (x i)) -
    Matrix.vecMulVec x (J *ᵥ fun i => c ((a • x + ι *ᵥ v) i))
end GlobalTheory.HermEichler
namespace GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)
variable {c J}
end GlobalTheory.HermEichler
namespace GlobalTheory.HermEichler
variable {R : Type} [CommRing R] {c : R →+* R} {n m : ℕ} {J : Matrix (Fin n) (Fin n) R}
end GlobalTheory.HermEichler
namespace GlobalTheory.HermEichler
end GlobalTheory.HermEichler



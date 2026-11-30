-- Prove2me | Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:18:41.673701+00:00
-- url     : https://prove2.me/theorems/ca71a7bd-870d-4717-9095-69268be3b7db
-- title:
--   Unitary Invariant Hermitian Form Symm Eq Smul Trace
-- statement:
--   Definitions and structural lemmas for Unitary Invariant Hermitian Form Symm Eq Smul Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace GlobalTheory
namespace SymSqForm
variable {n : ℕ}
def Q (x y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := vecMulVec x y + vecMulVec y x
def e (i : Fin n) : Fin n → ℂ := Pi.single i 1
def Good (f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ) : Prop :=
  (∀ (a : ℂ) Z Z' W, f (a • Z + Z') W = a * f Z W + f Z' W) ∧ (∀ Z W, f W Z = star (f Z W)) ∧
    (∀ (k : Matrix.unitaryGroup (Fin n) ℂ) Z W, Z.IsSymm → W.IsSymm →
      f (k.1 * Z * k.1ᵀ) (k.1 * W * k.1ᵀ) = f Z W)
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}
end SymSqForm
end GlobalTheory



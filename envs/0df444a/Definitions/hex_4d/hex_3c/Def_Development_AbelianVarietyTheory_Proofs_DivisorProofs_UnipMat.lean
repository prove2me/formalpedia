-- Prove2me | Definitions.hex_4d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:46:13.301352+00:00
-- url     : https://prove2.me/theorems/4d3c45bf-a5c3-5cdb-8a0d-df6b5626cc27
-- title:
--   Unip Mat
-- statement:
--   Definitions and structural lemmas for Unip Mat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipMat.lean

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
namespace GlobalTheory.DblUnip
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}
def unipMat (c : R →+* R) (J : Matrix (Fin d) (Fin d) R) (x₀ y₀ : Fin d → R) (β : R) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R :=
  fromBlocks 1 (β • vecMulVec x₀ (J *ᵥ fun i => c (y₀ i))) (-(c β) • vecMulVec y₀ (J *ᵥ fun i => c (x₀ i))) 1
def diagMat (c : R →+* R) (J : Matrix (Fin d) (Fin d) R) (x₀ y₀ : Fin d → R) (β : R) : Matrix (Fin d) (Fin d) R :=
  1 - c β • vecMulVec y₀ (J *ᵥ fun i => c (x₀ i))
end GlobalTheory.DblUnip
end



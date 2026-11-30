-- Prove2me | Definitions.hex_61.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrylovApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrylovApply
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T21:00:20.402894+00:00
-- url     : https://prove2.me/theorems/61c95292-2967-4f54-a811-684105d8462e
-- title:
--   Krylov Apply
-- statement:
--   Definitions and structural lemmas for Krylov Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KrylovApply.lean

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
namespace GlobalTheory.LeviDesc.Krylov
def krylov {F : Type} [CommRing F] {r : ℕ} (y : Matrix (Fin r) (Fin r) F) (e : Fin r → F) :
    Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i j => Matrix.mulVec (y ^ (j : ℕ)) e i
end GlobalTheory.LeviDesc.Krylov



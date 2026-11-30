-- Prove2me | Definitions.hex_03.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspidalAtAllCuspsSL2SlashIntMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspidalAtAllCuspsSL2SlashIntMatrix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:57:18.84134+00:00
-- url     : https://prove2.me/theorems/03ddbe97-8afc-5dd7-b32c-f06419dd6343
-- title:
--   Is Cuspidal At All Cusps SL2 Slash Int Matrix
-- statement:
--   Definitions and structural lemmas for Is Cuspidal At All Cusps SL2 Slash Int Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspidalAtAllCuspsSL2SlashIntMatrix.lean

import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
noncomputable section
namespace GlobalTheory.HeckeFamilyMatrices
def toGLQ (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℚ).mapMatrix M)
    (by rw [← RingHom.map_det]; simpa using hM)
end GlobalTheory.HeckeFamilyMatrices



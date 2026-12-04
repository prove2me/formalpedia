-- Prove2me | Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:16:06.095729+00:00
-- url     : https://prove2.me/theorems/ae1ea1ea-96ea-5a36-998b-e2cae29b643a
-- title:
--   Conj Low Uni
-- statement:
--   Definitions and structural lemmas for Conj Low Uni, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjLowUni.lean

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SchurExt
section LowerUnipotent
variable {R : Type} [CommRing R] {m r : ℕ}
def lowUni (Y : Matrix (Fin (r + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R :=
  unblk (Matrix.fromBlocks 1 0 Y 1)
def conjLowUni (Y : Matrix (Fin (r + 1)) (Fin (m + 1)) R) (k : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) :
    Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R :=
  lowUni Y * k * lowUni (-Y)
end LowerUnipotent
end GlobalTheory.SchurExt



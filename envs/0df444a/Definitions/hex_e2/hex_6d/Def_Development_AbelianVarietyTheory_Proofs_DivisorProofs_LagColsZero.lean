-- Prove2me | Definitions.hex_e2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagColsZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagColsZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:05.91872+00:00
-- url     : https://prove2.me/theorems/e26d1254-1e94-54c3-9707-9fb97d8ab035
-- title:
--   Lag Cols Zero
-- statement:
--   Definitions and structural lemmas for Lag Cols Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagColsZero.lean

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
namespace GlobalTheory.DblSiegel
def lagCols {R : Type} [Zero R] {d d₁ : ℕ} (x : Fin d → R) (ι : Matrix (Fin d) (Fin d₁) R) :
    Matrix (Fin d ⊕ Fin d) (Fin 2 ⊕ Fin d₁) R :=
  Matrix.fromCols (Matrix.of fun r k => ![Sum.elim x 0, Sum.elim 0 x] k r) (Matrix.fromRows ι ι)
end GlobalTheory.DblSiegel



-- Prove2me | Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationsEqualTracesConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationsEqualTracesConjugate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:22:02.630927+00:00
-- url     : https://prove2.me/theorems/e6c91613-76c9-5c39-88d0-6d125f6655a2
-- title:
--   Representations Equal Traces Conjugate
-- statement:
--   Definitions and structural lemmas for Representations Equal Traces Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationsEqualTracesConjugate.lean

import Mathlib
import Definitions.hex_40.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulMulEqOfTraceEq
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
def piMatUnit {I : Type} [DecidableEq I] (m : ℕ) (τ : I) (i j : Fin m) :
    I → Matrix (Fin m) (Fin m) ℂ :=
  Pi.single τ (Matrix.single i j 1)
end GlobalTheory



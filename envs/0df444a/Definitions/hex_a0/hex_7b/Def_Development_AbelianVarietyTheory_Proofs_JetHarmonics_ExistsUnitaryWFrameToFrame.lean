-- Prove2me | Definitions.hex_a0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUnitaryWFrameToFrame
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUnitaryWFrameToFrame
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:40:26.382104+00:00
-- url     : https://prove2.me/theorems/a07bdb19-1e97-56be-b505-f5b153a3917f
-- title:
--   Exists Unitary WFrame To Frame
-- statement:
--   Definitions and structural lemmas for Exists Unitary WFrame To Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsUnitaryWFrameToFrame.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open Formalism.FourierDecayAlt.P
namespace GlobalTheory.FrameTrans
variable {k r : ℕ}
noncomputable def swapMat (H : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (B B' : Fin k → Fin (2 * r + k + 1) → ℂ) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
  1 + Matrix.of fun p q => ∑ c, (B' c p - B c p) * herm H (bvec q) (B c)
end GlobalTheory.FrameTrans
namespace GlobalTheory
end GlobalTheory



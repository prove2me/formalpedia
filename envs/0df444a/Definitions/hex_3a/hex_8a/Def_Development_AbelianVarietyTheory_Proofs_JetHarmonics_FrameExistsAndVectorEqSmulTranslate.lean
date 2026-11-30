-- Prove2me | Definitions.hex_3a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExistsAndVectorEqSmulTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExistsAndVectorEqSmulTranslate
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:53:02.502034+00:00
-- url     : https://prove2.me/theorems/3a8a5540-2a08-59e3-a53d-4d406c18864c
-- title:
--   Frame Exists And Vector Eq Smul Translate
-- statement:
--   Definitions and structural lemmas for Frame Exists And Vector Eq Smul Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameExistsAndVectorEqSmulTranslate.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_a0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUnitaryWFrameToFrame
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
namespace GlobalTheory
open Formalism.FourierDecayAlt.P
end GlobalTheory



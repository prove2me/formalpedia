-- Prove2me | Definitions.hex_1a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExpansionUwGroup
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExpansionUwGroup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:06:22.428806+00:00
-- url     : https://prove2.me/theorems/1a9273e9-c73b-4d56-9d32-f0dd212fa8bd
-- title:
--   Frame Expansion Uw Group
-- statement:
--   Definitions and structural lemmas for Frame Expansion Uw Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameExpansionUwGroup.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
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
namespace GlobalTheory.FrameExpansion
end GlobalTheory.FrameExpansion



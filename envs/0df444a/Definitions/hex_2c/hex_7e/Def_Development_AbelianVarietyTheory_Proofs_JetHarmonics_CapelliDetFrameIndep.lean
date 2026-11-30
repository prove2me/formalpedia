-- Prove2me | Definitions.hex_2c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetFrameIndep
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetFrameIndep
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:10:24.417056+00:00
-- url     : https://prove2.me/theorems/2c7edba0-cc54-5064-9a5f-b11d72819937
-- title:
--   Capelli Det Frame Indep
-- statement:
--   Definitions and structural lemmas for Capelli Det Frame Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliDetFrameIndep.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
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
namespace GlobalTheory
end GlobalTheory



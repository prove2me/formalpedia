-- Prove2me | Definitions.hex_c7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSqContractLe
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSqContractLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:39:05.220018+00:00
-- url     : https://prove2.me/theorems/c77531b3-7c08-563f-86f5-d3f2cd393a25
-- title:
--   Norm Sq Contract Le
-- statement:
--   Definitions and structural lemmas for Norm Sq Contract Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormSqContractLe.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_1a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExpansionUwGroup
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
namespace GlobalTheory.ContractLinear
open Formalism.FourierDecayAlt.P
end GlobalTheory.ContractLinear



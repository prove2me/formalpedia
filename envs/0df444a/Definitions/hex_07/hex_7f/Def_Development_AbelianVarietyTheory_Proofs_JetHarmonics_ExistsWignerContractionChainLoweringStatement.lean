-- Prove2me | Definitions.hex_07.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainLoweringStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainLoweringStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:13:39.483049+00:00
-- url     : https://prove2.me/theorems/077f4d83-bc65-523b-9a2a-d41e2eac6d1d
-- title:
--   Exists Wigner Contraction Chain Lowering Statement
-- statement:
--   Definitions and structural lemmas for Exists Wigner Contraction Chain Lowering Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsWignerContractionChainLoweringStatement.lean

import Mathlib
import Definitions.hex_23.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainLowering
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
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



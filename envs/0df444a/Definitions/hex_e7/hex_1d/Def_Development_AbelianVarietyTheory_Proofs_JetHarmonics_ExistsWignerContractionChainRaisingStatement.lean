-- Prove2me | Definitions.hex_e7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainRaisingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainRaisingStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:30:32.02748+00:00
-- url     : https://prove2.me/theorems/e71dc1c7-8865-57e7-bcf1-a39ffece6cf7
-- title:
--   Exists Wigner Contraction Chain Raising Statement
-- statement:
--   Definitions and structural lemmas for Exists Wigner Contraction Chain Raising Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsWignerContractionChainRaisingStatement.lean

import Mathlib
import Definitions.hex_b9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainRaising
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



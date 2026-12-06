-- Prove2me | Definitions.hex_a9.hex_92.Def_Development_AutomorphicArithmetic_DivisorFrames_GelfandElementMemAdjoinCapelliCoeffs
-- name    : Development_AutomorphicArithmetic_DivisorFrames_GelfandElementMemAdjoinCapelliCoeffs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T17:47:46.656577+00:00
-- url     : https://prove2.me/theorems/a992d3aa-1fd6-5f9b-a521-831a612cb760
-- title:
--   Gelfand Element Mem Adjoin Capelli Coeffs
-- statement:
--   Definitions and structural lemmas for Gelfand Element Mem Adjoin Capelli Coeffs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/GelfandElementMemAdjoinCapelliCoeffs.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_9d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TracedQminorComatrixTruncatedInverseStatement
import Definitions.hex_70.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetAddOneSubEqSumQminorStatement
import Definitions.hex_f1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonicStatement
import Definitions.hex_88.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemSubmoduleOfComplexPolyValuesMemStatement
import Definitions.hex_40.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QminorPolyMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL GlobalTheory.TorFin



-- Prove2me | Definitions.hex_11.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordBoundCompactSupportCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordBoundCompactSupportCoefficients
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:12:14.002519+00:00
-- url     : https://prove2.me/theorems/1139fb0b-f147-5638-b9ff-ac0dfd2bcc5d
-- title:
--   Word Bound Compact Support Coefficients
-- statement:
--   Definitions and structural lemmas for Word Bound Compact Support Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordBoundCompactSupportCoefficients.lean

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_6e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRadialPartPolyDiffOperatorClosedStatement
import Definitions.hex_68.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsMulGOfSmoothLog
import Definitions.hex_7c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorRadialPointwiseBoundStatement
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialPictureSmulCutoffGMultiplierStatement
import Definitions.hex_6c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BigCellVectorNormEqRadialValueNormStatement
import Definitions.hex_b5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLPlanAsm
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_5a.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFacts
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
end GlobalTheory.HatNF



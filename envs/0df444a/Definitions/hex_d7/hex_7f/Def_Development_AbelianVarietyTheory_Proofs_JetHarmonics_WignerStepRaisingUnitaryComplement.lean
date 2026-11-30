-- Prove2me | Definitions.hex_d7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerStepRaisingUnitaryComplement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerStepRaisingUnitaryComplement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:16:48.271399+00:00
-- url     : https://prove2.me/theorems/d77f8add-dcea-574f-9b3c-dccb70af26b1
-- title:
--   Wigner Step Raising Unitary Complement
-- statement:
--   Definitions and structural lemmas for Wigner Step Raising Unitary Complement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerStepRaisingUnitaryComplement.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_ea.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameExtension
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_14.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpNormSumSmulSqLe
import Definitions.hex_f3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HypAndAdj
import Definitions.hex_c4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriRaisingSubmoduleGlSuccStatement
import Definitions.hex_1e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTypeOfIrreducibleStable
import Definitions.hex_20.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoefHasDerivAt
import Definitions.hex_e0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTensorStandardRep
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
namespace GlobalTheory.WigSh
end GlobalTheory.WigSh



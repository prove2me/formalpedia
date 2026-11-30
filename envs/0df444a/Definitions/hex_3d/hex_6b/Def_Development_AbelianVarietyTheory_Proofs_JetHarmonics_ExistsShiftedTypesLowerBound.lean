-- Prove2me | Definitions.hex_3d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedTypesLowerBound
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedTypesLowerBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:49.931079+00:00
-- url     : https://prove2.me/theorems/3d6b2cf9-85b0-5392-97ce-78bc19578b6e
-- title:
--   Exists Shifted Types Lower Bound
-- statement:
--   Definitions and structural lemmas for Exists Shifted Types Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsShiftedTypesLowerBound.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_07.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainLoweringStatement
import Definitions.hex_e7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainRaisingStatement
import Definitions.hex_3a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExistsAndVectorEqSmulTranslate
import Definitions.hex_f3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HypAndAdj
import Definitions.hex_f4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntCoordsOfRegularParam
import Definitions.hex_a3.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormAdjointApplyOfNormPreserving
import Definitions.hex_0b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSqAdjointAddGeOfJointEigenspaces
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChainLowerBound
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



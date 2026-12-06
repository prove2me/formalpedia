-- Prove2me | Definitions.hex_11.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsCoefContinuousOn
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsCoefContinuousOn
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:03:38.694363+00:00
-- url     : https://prove2.me/theorems/11fc8389-bbef-5f15-ac32-099e3ffc81f2
-- title:
--   Is Coef Continuous On
-- statement:
--   Definitions and structural lemmas for Is Coef Continuous On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsCoefContinuousOn.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_41.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AemeasurableBesselNormIntegrandBigCellStatement
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.SupMeas
end GlobalTheory.SupMeas



-- Prove2me | Definitions.hex_41.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenGapCoef
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenGapCoef
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:48:23.314498+00:00
-- url     : https://prove2.me/theorems/418b4929-27e9-5fa9-9125-8e73a3b7c74e
-- title:
--   Capelli Eigen Gap Coef
-- statement:
--   Definitions and structural lemmas for Capelli Eigen Gap Coef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliEigenGapCoef.lean

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Definitions.hex_f3.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliKFiniteCoefficient
import Definitions.hex_74.hex_05.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselPeriodAdjointPair
import Definitions.hex_0c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliEigenvalueKFiniteDiscreteSeriesCoeffStatement
import Definitions.hex_dd.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentredCapelliOperatorFormsAgreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory
end GlobalTheory
end



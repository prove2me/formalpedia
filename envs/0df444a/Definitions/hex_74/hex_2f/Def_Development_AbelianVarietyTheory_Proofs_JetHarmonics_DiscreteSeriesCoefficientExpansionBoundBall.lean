-- Prove2me | Definitions.hex_74.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefficientExpansionBoundBall
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefficientExpansionBoundBall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T00:17:55.665213+00:00
-- url     : https://prove2.me/theorems/742f4e73-f647-558b-8a6c-8f1bf352bfd8
-- title:
--   Discrete Series Coefficient Expansion Bound Ball
-- statement:
--   Definitions and structural lemmas for Discrete Series Coefficient Expansion Bound Ball, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DiscreteSeriesCoefficientExpansionBoundBall.lean

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Definitions.hex_1f.hex_ba.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveBallEstimateWeightedDualAlt
import Definitions.hex_d6.hex_70.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveInputsOfHypothesesGlobal
import Definitions.hex_52.hex_60.Def_CompanionTheory_AutomorphicTheory_PieriRules_InfinitesimalCharacterDiscreteSeries
import Definitions.hex_8c.hex_0e.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanGapSmall
import Definitions.hex_f3.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliKFiniteCoefficient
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
namespace GlobalTheory
end GlobalTheory



-- Prove2me | Definitions.hex_19.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapBoundDual
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapBoundDual
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:38:38.287334+00:00
-- url     : https://prove2.me/theorems/198966ce-91ce-5c4b-95ae-d89ca70180ac
-- title:
--   Bessel Setting Gap Bound Dual
-- statement:
--   Definitions and structural lemmas for Bessel Setting Gap Bound Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSettingGapBoundDual.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_16.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalPropertiesStatement
import Definitions.hex_3a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupParameterMeasurePreservingStatement
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecayThresholdsOfSpectralGapConditionStatement
import Definitions.hex_74.hex_05.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselPeriodAdjointPair
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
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
namespace GlobalTheory
end GlobalTheory



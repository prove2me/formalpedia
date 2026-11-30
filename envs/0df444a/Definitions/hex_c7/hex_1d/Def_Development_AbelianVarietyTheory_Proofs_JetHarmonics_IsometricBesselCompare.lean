-- Prove2me | Definitions.hex_c7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselCompare
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselCompare
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:12.218972+00:00
-- url     : https://prove2.me/theorems/c71dd750-b14a-56e6-8df5-0901bde4f6a6
-- title:
--   Isometric Bessel Compare
-- statement:
--   Definitions and structural lemmas for Isometric Bessel Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsometricBesselCompare.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_e9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselSideBoundStatement
import Definitions.hex_41.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureIntegralRmulBesselGroupStatement
import Definitions.hex_f9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAtStatement
import Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesParameterUnique
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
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
noncomputable section
namespace GlobalTheory.BesselOrth
section L2
variable {X E : Type} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
end L2
end GlobalTheory.BesselOrth
namespace GlobalTheory
open BesselOrth Formalism.FourierDecayAlt.P
end GlobalTheory
end



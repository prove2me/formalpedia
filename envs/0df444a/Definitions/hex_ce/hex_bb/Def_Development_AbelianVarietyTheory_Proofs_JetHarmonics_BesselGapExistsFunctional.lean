-- Prove2me | Definitions.hex_ce.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsFunctional
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsFunctional
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:10:51.57416+00:00
-- url     : https://prove2.me/theorems/cebb2461-1206-5ae0-b33d-9ec16e7c147f
-- title:
--   Bessel Gap Exists Functional
-- statement:
--   Definitions and structural lemmas for Bessel Gap Exists Functional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselGapExistsFunctional.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapDimensionFormulaStatement
import Definitions.hex_2d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapNormIdentityStatement
import Definitions.hex_79.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapVanishingStatement
import Definitions.hex_15.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PositiveRankOneProportionalStatement
import Definitions.hex_41.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsNonzeroStatement
import Definitions.hex_96.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsKTypeNonzeroBessel
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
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



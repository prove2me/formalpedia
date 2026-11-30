-- Prove2me | Definitions.hex_35.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapDecay
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapDecay
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:01:13.155224+00:00
-- url     : https://prove2.me/theorems/35bfb94c-e1bb-542a-b126-669acf22ddd5
-- title:
--   Bessel Setting Gap Decay
-- statement:
--   Definitions and structural lemmas for Bessel Setting Gap Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSettingGapDecay.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapBoundStatement
import Definitions.hex_0f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapBoundDualStatement
import Definitions.hex_bb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionLocalityInvariantFactorFiniteSumStatement
import Definitions.hex_79.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FactorisationOfConjHomogeneousAndHomogeneousStatement
import Definitions.hex_8d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselPeriodAdjointPairStatement
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecayThresholdsOfSpectralGapConditionStatement
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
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
namespace GlobalTheory.BesselOrbital
end GlobalTheory.BesselOrbital



-- Prove2me | Definitions.hex_50.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentClosure
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentClosure
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:18:29.327166+00:00
-- url     : https://prove2.me/theorems/50c5d10c-6a9b-5fef-8b9f-6679aa7038aa
-- title:
--   Family Setup Moment Closure
-- statement:
--   Definitions and structural lemmas for Family Setup Moment Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupMomentClosure.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_c4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimateStatement
import Definitions.hex_84.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentWeightedStatement
import Definitions.hex_9a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowthStatement
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_e8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentRecursionStatement
import Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LenEqOfUnitriangular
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
namespace GlobalTheory.WedgeKappa
end GlobalTheory.WedgeKappa



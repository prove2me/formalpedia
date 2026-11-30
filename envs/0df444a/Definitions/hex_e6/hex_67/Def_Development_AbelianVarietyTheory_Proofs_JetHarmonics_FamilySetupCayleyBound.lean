-- Prove2me | Definitions.hex_e6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyBound
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:30:29.067084+00:00
-- url     : https://prove2.me/theorems/e667f223-dfac-5930-a097-0dd4701423a4
-- title:
--   Family Setup Cayley Bound
-- statement:
--   Definitions and structural lemmas for Family Setup Cayley Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupCayleyBound.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_be.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevEAddTwo
import Definitions.hex_12.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlModuleLevelSumNormSqLeStatement
import Definitions.hex_51.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyEndomorphismsModularStatement
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCayleySideBoundStatement
import Definitions.hex_9a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowthStatement
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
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
namespace GlobalTheory.RatioMoment
end GlobalTheory.RatioMoment



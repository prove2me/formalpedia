-- Prove2me | Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KappaBound
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_KappaBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T18:22:57.103351+00:00
-- url     : https://prove2.me/theorems/effb10ef-e8d6-50bb-9108-632a0e788adb
-- title:
--   Kappa Bound
-- statement:
--   Definitions and structural lemmas for Kappa Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KappaBound.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimate
import Definitions.hex_b3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentWeighted
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowth
import Definitions.hex_9c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModel
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassBoundLowTypesStatement
import Definitions.hex_54.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagWedgeFixedAndLengthEqProdDistancesStatement
import Definitions.hex_50.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentClosure
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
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
namespace GlobalTheory.WedgeKappaL
end GlobalTheory.WedgeKappaL



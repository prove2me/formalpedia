-- Prove2me | Definitions.hex_c3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_N1AddEZLe
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_N1AddEZLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:58:09.051465+00:00
-- url     : https://prove2.me/theorems/c3c68c80-6d65-5661-ac01-908a23b200af
-- title:
--   N1 Add EZLe
-- statement:
--   Definitions and structural lemmas for N1 Add EZLe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/N1AddEZLe.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselGapStatement
import Definitions.hex_e3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRegularRepBesselBigCellVectorEqBesselStatement
import Definitions.hex_e5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyFunctionalSpanDualStatement
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermCmpWedgeEqDet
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
namespace GlobalTheory.SuppliedPieri
end GlobalTheory.SuppliedPieri



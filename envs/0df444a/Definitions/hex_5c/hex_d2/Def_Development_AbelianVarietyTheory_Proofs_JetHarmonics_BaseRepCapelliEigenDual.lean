-- Prove2me | Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BaseRepCapelliEigenDual
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BaseRepCapelliEigenDual
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:02:35.119863+00:00
-- url     : https://prove2.me/theorems/5cd25a60-1cef-5267-9c53-5371846bf9f2
-- title:
--   Base Rep Capelli Eigen Dual
-- statement:
--   Definitions and structural lemmas for Base Rep Capelli Eigen Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BaseRepCapelliEigenDual.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_51.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapDecayStatement
import Definitions.hex_7a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingUniformConstantStatement
import Definitions.hex_f3.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliKFiniteCoefficient
import Definitions.hex_8d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselPeriodAdjointPairStatement
import Definitions.hex_e3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRegularRepBesselBigCellVectorEqBesselStatement
import Definitions.hex_a3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSqStatement
import Definitions.hex_41.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AemeasurableBesselNormIntegrandBigCellStatement
import Definitions.hex_51.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFamilyFunctionalsStatement
import Definitions.hex_a0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyThroughDiscreteSeries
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
namespace GlobalTheory.CoefZero
end GlobalTheory.CoefZero



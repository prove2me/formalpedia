-- Prove2me | Definitions.hex_e2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BaseRepCapelliEigen
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BaseRepCapelliEigen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:10.749484+00:00
-- url     : https://prove2.me/theorems/e290f727-9887-50f7-ac8d-26d4919d2629
-- title:
--   Base Rep Capelli Eigen
-- statement:
--   Definitions and structural lemmas for Base Rep Capelli Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BaseRepCapelliEigen.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_7a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingUniformConstantStatement
import Definitions.hex_e0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliKFiniteCoefficientStatement
import Definitions.hex_a3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSqStatement
import Definitions.hex_51.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFamilyFunctionalsStatement
import Definitions.hex_37.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyFunctionalCoefficientStatement
import Definitions.hex_97.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyFunctionalSpanStatement
import Definitions.hex_cd.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGapsStatement
import Definitions.hex_a0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyThroughDiscreteSeries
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



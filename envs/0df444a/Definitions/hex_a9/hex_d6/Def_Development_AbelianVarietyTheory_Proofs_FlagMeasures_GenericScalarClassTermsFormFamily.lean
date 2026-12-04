-- Prove2me | Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericScalarClassTermsFormFamily
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericScalarClassTermsFormFamily
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:36:34.33506+00:00
-- url     : https://prove2.me/theorems/a9d64a38-b1ab-5ee7-a1cd-775b7bd5d15a
-- title:
--   Generic Scalar Class Terms Form Family
-- statement:
--   Definitions and structural lemmas for Generic Scalar Class Terms Form Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericScalarClassTermsFormFamily.lean

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_e4.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericTermsScalarClassesFormFamilyStatement
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOneScalarPairSymmetricStatement
import Definitions.hex_d5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarCorankOnePairsTransStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SnFamGenAll
end GlobalTheory.SnFamGenAll



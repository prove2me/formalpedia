-- Prove2me | Definitions.hex_a7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericScalarClassTermsFormFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericScalarClassTermsFormFamilyStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:06:18.740596+00:00
-- url     : https://prove2.me/theorems/a7d148aa-95c1-55a6-a64d-d56ba03efde7
-- title:
--   Generic Scalar Class Terms Form Family Statement
-- statement:
--   Definitions and structural lemmas for Generic Scalar Class Terms Form Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericScalarClassTermsFormFamilyStatement.lean

import Mathlib
import Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericScalarClassTermsFormFamily
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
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



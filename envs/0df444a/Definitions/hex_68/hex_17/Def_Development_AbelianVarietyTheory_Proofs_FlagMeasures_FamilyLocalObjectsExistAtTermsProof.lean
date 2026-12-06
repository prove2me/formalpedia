-- Prove2me | Definitions.hex_68.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyLocalObjectsExistAtTermsProof
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyLocalObjectsExistAtTermsProof
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:00:42.444481+00:00
-- url     : https://prove2.me/theorems/6817977b-5c1d-591c-8ee0-5f3e776d4030
-- title:
--   Family Local Objects Exist At Terms Proof
-- statement:
--   Definitions and structural lemmas for Family Local Objects Exist At Terms Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FamilyLocalObjectsExistAtTermsProof.lean

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_d8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalObjectFamilyClassesDetermineRowsStatement
import Definitions.hex_e5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericFamilyClassesDetermineRowsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  Formalism.L2.SG.FamDefs Formalism.MainNotions.S.LocNG
namespace GlobalTheory.SnFam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.SnFam



-- Prove2me | solution 1 for GlobalTheory.T.size_bound_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:46:18.47077+00:00
-- url     : https://prove2.me/submissions/0738d7aa-1823-422f-8ab7-2bf60c77806e

import Mathlib
import Definitions.hex_9d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeBoundStatement
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeBoundStatementStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_42.hex_61.Thm_GlobalTheory_CovTop_SizeRows_size
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Size := by
  first | exact @GlobalTheory.CovTop.SizeRows.size | exact GlobalTheory.CovTop.SizeRows.size | (intros; apply GlobalTheory.CovTop.SizeRows.size <;> assumption)
end _root_.GlobalTheory.T

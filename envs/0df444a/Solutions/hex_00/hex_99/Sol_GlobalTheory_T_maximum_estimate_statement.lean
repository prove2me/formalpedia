-- Prove2me | solution 1 for GlobalTheory.T.maximum_estimate_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:02:08.49848+00:00
-- url     : https://prove2.me/submissions/81f69189-ee47-4fb0-bd19-6641064b337f

import Mathlib
import Definitions.hex_7a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximumEstimateStatement
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximumEstimateStatementStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d4.hex_55.Thm_GlobalTheory_BigOn_maxSt
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : MaxSt := by
  first | exact @GlobalTheory.BigOn.maxSt | exact GlobalTheory.BigOn.maxSt | (intros; apply GlobalTheory.BigOn.maxSt <;> assumption)
end _root_.GlobalTheory.T

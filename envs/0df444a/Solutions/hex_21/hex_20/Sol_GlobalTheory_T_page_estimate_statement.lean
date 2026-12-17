-- Prove2me | solution 1 for GlobalTheory.T.page_estimate_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:28.549267+00:00
-- url     : https://prove2.me/submissions/67aed178-7ab3-49ad-97b7-e6ca063f1d9a

import Mathlib
import Definitions.hex_86.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PageEstimateStatement
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PageEstimateStatementStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_4f.hex_bf.Thm_GlobalTheory_BigOn_pageSt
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
theorem _root_.solution : PageSt := by
  first | exact @GlobalTheory.BigOn.pageSt | exact GlobalTheory.BigOn.pageSt | (intros; apply GlobalTheory.BigOn.pageSt <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.locOpMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:25:36.658224+00:00
-- url     : https://prove2.me/submissions/64308bd9-b48f-446e-85ea-312d44201fe1

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_ab.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPublished
import Theorems.hex_a1.hex_ab.Thm_GlobalTheory_ThK_LemF_locOpMul_of_actsEx
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_T_theta_action_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThK.LemF
theorem _root_.solution (hP : GlobalTheory.FunPr.Hypotheses₂) : LocOpMul := locOpMul_of_actsEx (GlobalTheory.T.theta_action_exists hP)
end GlobalTheory.ThK.LemF

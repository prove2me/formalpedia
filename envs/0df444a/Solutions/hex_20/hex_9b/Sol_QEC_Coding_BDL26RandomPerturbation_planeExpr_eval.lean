-- Prove2me | solution 1 for QEC.Coding.BDL26RandomPerturbation.planeExpr_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T11:44:31.657862+00:00
-- url     : https://prove2.me/submissions/6debbc5a-cce5-44ad-b605-09c08571c304

import Definitions.hex_1b.hex_c6.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_TriangleDecision
import Definitions.hex_e6.hex_88.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ExactRealProgram
import Theorems.hex_b3.hex_d1.Thm_QEC_Coding_BDL26RandomPerturbation_vertexExpr_eval
import Theorems.hex_0d.hex_85.Thm_QEC_Coding_BDL26RandomPerturbation_centerExpr_eval
import Theorems.hex_f2.hex_81.Thm_QEC_Coding_BDL26RandomPerturbation_planeUExpr_eval
import Theorems.hex_fe.hex_62.Thm_QEC_Coding_BDL26RandomPerturbation_planeVExpr_eval
import Theorems.hex_c6.hex_e6.Thm_QEC_Coding_ProbabilisticConstruction_SphericalCap_axialEquiv_fst
import Theorems.hex_06.hex_0b.Thm_QEC_Coding_ProbabilisticConstruction_SphericalCap_axialEquiv_snd_apply
import Theorems.hex_0f.hex_f1.Thm_QEC_Coding_ProbabilisticConstruction_SphericalCap_barycenterMap_apply
attribute [local simp] QEC.Coding.ProbabilisticConstruction.SphericalCap.axialEquiv_fst
attribute [local simp] QEC.Coding.ProbabilisticConstruction.SphericalCap.axialEquiv_snd_apply
attribute [local simp] QEC.Coding.ProbabilisticConstruction.SphericalCap.barycenterMap_apply


attribute [local simp] QEC.Coding.BDL26RandomPerturbation.vertexExpr_eval
attribute [local simp] QEC.Coding.BDL26RandomPerturbation.centerExpr_eval

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open scoped InnerProductSpace BigOperators
namespace QEC.Coding.BDL26RandomPerturbation
theorem _root_.solution (j : Fin 3) (a : Fin 3 → Space) (z : Space) (ρ : ℝ) :
    (planeExpr j).eval a z ρ = planePoint a z j := by
  simp only [planeExpr,addExpr,smulExpr,subExpr,RealExpr.eval,
    planeUExpr_eval,planeVExpr_eval,vertexExpr_eval]
  rfl
end QEC.Coding.BDL26RandomPerturbation

-- Prove2me | solution 1 for GlobalTheory.TautFlag.isometric_grLB_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:28:33.860395+00:00
-- url     : https://prove2.me/submissions/609b4955-bcdb-4e90-b02b-6e382c45fe73

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_f2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1
import Theorems.hex_ed.hex_59.Thm_P2M_GlobalTheory_TautFlag_g_adapt__quot_ebd82f40cfbf
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_TautFlag_nsqV_eq_one_add
import Theorems.hex_18.hex_17.Thm_GlobalTheory_TautFlag_det_quotGram_one_add
import Theorems.hex_35.hex_6a.Thm_GlobalTheory_TautFlag_fubini_study_weight_chart_eq
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_bb.hex_37.Thm_P2M_GlobalTheory_TautFlag_gram_adapt__190c8dcab31b
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ProjSpace GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Points
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.TautFlag
variable {σ : ℤ →+* ℂ}
namespace GlobalTheory.TautFlag
theorem _root_.solution : (VMetric.grLB flag 1 stdH.cInf).Isometric (hermitianTwistingSheaf ℤ 1) := by
  refine HermLB.Isometric.symm (HermLB.isometric_of_chart (L := hermitianTwistingSheaf ℤ 1) (M := VMetric.grLB flag 1 stdH.cInf)
    (fun j : Fin 2 => (adapt₁ j).quot) (fun _ => le_rfl)
    (fun x j j' _ _ => congrArg (gm (𝟙 _) x _) (g_adapt₁_quot j j').symm) fun σ j y hy => ?_)
  have e := ((stdH.h.stepMet flag 1).met σ).quot_G (VMetric.stepSeq_shortExact flag 1)
    (flag.isVB (Fin.castSucc 1)) (flag.isVB_gr 1) (adapt₁ j) hy
  have e₂ := e.trans (congrArg quotGram (gram_adapt₁ j hy))
  refine (congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => -Real.log M.det.re) e₂).trans
    (Eq.trans ?_ (fubini_study_weight_chart_eq j hy).symm)
  beta_reduce
  rw [nsqV_eq_one_add j hy, det_quotGram_one_add, Complex.ofReal_re, Real.log_inv, neg_neg]
end GlobalTheory.TautFlag

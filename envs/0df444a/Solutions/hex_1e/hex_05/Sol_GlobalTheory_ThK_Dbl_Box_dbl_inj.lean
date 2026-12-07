-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.dbl_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:30:39.490285+00:00
-- url     : https://prove2.me/submissions/5bf57596-8518-4ad1-a990-402605f7d7ef

import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxSec
import Definitions.hex_84.hex_cb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesS
import Definitions.hex_a6.hex_d2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RatEquiv
import Definitions.hex_d3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzDeterminedBySchrodingerThetaValues
import Definitions.hex_b4.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SiegelWeilAnisoOf
import Theorems.hex_8e.hex_5c.Thm_GlobalTheory_ThK_Dbl_Box_theta_inj
import Theorems.hex_11.hex_90.Thm_GlobalTheory_ThK_Dbl_Box_schr_schr
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_ae.hex_0e.Thm_GlobalTheory_FinWeilForm_unique
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_5f.hex_27.Thm_GlobalTheory_FunObj_IsSquareConst_unique
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_Grid_InCosetOf_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_9f.hex_7d.Thm_GlobalTheory_HeisSchA_schr_mem_schA
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_3e.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckeIntertwinersInert_IsInertOp_unique
import Theorems.hex_cb.hex_ad.Thm_GlobalTheory_IndefiniteRowSideFullHecke_VolumePerpendicular_IsVol_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_e2.hex_49.Thm_GlobalTheory_RatAut_IsScalar_unique
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_18.hex_9c.Thm_GlobalTheory_StepData_IsColChar_unique
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_26.hex_35.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_unique
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {κ : Type} [Fintype κ] {m n : ℕ} {A : Spc F E m} {Y : Spc F E n} {B : Base F E} {ψ : AddChar (AF F) ℂ}
variable {dd} {χ : Chr F E} {om S l}
namespace GlobalTheory.ThK.Dbl.Box
theorem _root_.solution (hψ : IsStd ψ) (h : IsDbl (σ := σ) (A := A) (Y := Y) (κ := κ) ψ dd χ om S l) {Φ} (hΦ : Φ ∈ schA F κ)
    (h0 : ∀ w, l (dd.rho ψ w Φ) = 0) : Φ = 0 := theta_inj hψ hΦ fun w => by
  obtain ⟨w, rfl⟩ := dd.e.surjective w
  refine (h.theta _ (GlobalTheory.HeisSchA.schr_mem_schA ψ hψ _ Φ hΦ)).unique (by
    convert hasSum_zero with y
    obtain ⟨c, e⟩ := schr_schr (ψ := ψ) (dd.e (incM F (Matrix.fromCols y (-y)))) (dd.e w)
    rw [Darboux.rho, e, map_smul, ← map_add, ← Darboux.rho, h0, smul_zero])
end GlobalTheory.ThK.Dbl.Box

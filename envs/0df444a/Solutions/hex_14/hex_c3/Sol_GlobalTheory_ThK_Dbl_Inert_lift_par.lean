-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Inert.lift_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:06:07.852406+00:00
-- url     : https://prove2.me/submissions/b54bd434-f99a-4ef8-a7c5-b8fdb0e88399

import Definitions.hex_78.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnr
import Definitions.hex_6c.hex_e4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertA
import Definitions.hex_3b.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertN
import Definitions.hex_2f.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_ExistsSelfDual
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_f0.hex_07.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInert
import Theorems.hex_9e.hex_00.Thm_GlobalTheory_ThK_Dbl_Inert_dA_par
import Theorems.hex_91.hex_59.Thm_GlobalTheory_ThK_Dbl_Inert_diag_map
import Theorems.hex_f8.hex_48.Thm_GlobalTheory_ThK_Dbl_Inert_mat_lift2
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_01.hex_8c.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_comp
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_e8.hex_15.Thm_PositivityTheory_ThKH_Locpair_at_tensAt
import Theorems.hex_14.hex_8d.Thm_PositivityTheory_ThKH_Locpair_det_liftM
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Inert
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.LFun.InertChart PositivityTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locpair PositivityTheory.ThKH.Locrep
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt)
open GlobalTheory.Doubling (absE)
open GlobalTheory.Doubling (leviOf blkMat dblGram leviMat KeepsDiag)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} {Y : Spc F E n}
variable (hw : IsInertAt F E v w) {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E} (hc : IsConjAt σ h c)
  {a : GL (Fin n) (w.adicCompletion E)} (hH : cT c a.1 * ((incM F Y.J).map (piE h))ᵀ * a.1 = antiJ _ n)
namespace GlobalTheory.ThK.Dbl.Inert
theorem _root_.solution (p : PD c n) : ∃ t, IsPar (lift2 hw hc hH p) t ∧ At (evFin F v) ((Matrix.GeneralLinearGroup.det t).1 - 1) ∧
    piE h (Matrix.GeneralLinearGroup.det t).1 = aD c n p := by
  obtain ⟨t, ht⟩ : ∃ t : GL (Fin n) (AE F E), t.1 = up hw h _ (a.1 * leviMat finSumFinEquiv p.1.1.1 * (a⁻¹).1) :=
    ⟨Units.map ((up hw h _).comp (conjM a.mul_inv a.inv_mul)) (leviOf finSumFinEquiv _ p), rfl⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · change mat2 (lift2 hw hc hH p) * dg n (AE F E) = dg n (AE F E) * t.1
    rw [mat_lift2, ht]
    refine extW hw h ?_ ?_
    · rw [Matrix.map_mul, Matrix.map_mul, diag_map, up_pi, up_pi]
      exact dA_par a (GlobalTheory.Doubling.mem_siegelOf.1 p.2)
    · rw [Matrix.map_mul, Matrix.map_mul, up_aw, up_aw, Matrix.one_mul, Matrix.mul_one]
  · rw [Matrix.GeneralLinearGroup.val_det_apply, ht, up, MonoidHom.comp_apply, det_liftM]
    rw [show ∀ y, liftE E v y - 1 = tensAt E v (y - 1) from fun y => add_sub_cancel_left _ _]
    exact at_tensAt v _
  · rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det, RingHom.mapMatrix_apply, ht, up_pi, Matrix.det_units_conj]
    rfl
end GlobalTheory.ThK.Dbl.Inert

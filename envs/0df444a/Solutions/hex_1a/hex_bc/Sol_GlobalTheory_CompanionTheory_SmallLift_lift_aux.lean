-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmallLift.lift_aux
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:21:09.827024+00:00
-- url     : https://prove2.me/submissions/4ae9bec7-add7-404c-a389-253766b2fdc9

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_33.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Pull1RestrictPairRestriction
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_75.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackSecondCohomologyOfEq
import Definitions.hex_1e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveTorsorClassAdditiveStatement
import Definitions.hex_f9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOfSmulEqZero
import Theorems.hex_54.hex_81.Thm_GlobalTheory_CompanionTheory_SmallLift_exA_of_bc
import Theorems.hex_88.hex_0a.Thm_GlobalTheory_CompanionTheory_SmallLift_exB_of_bc
import Theorems.hex_e3.hex_ba.Thm_GlobalTheory_CompanionTheory_SmallLift_isSeparated_scheme
import Theorems.hex_c0.hex_fb.Thm_GlobalTheory_CompanionTheory_SmallLift_sq_mul
import Theorems.hex_72.hex_13.Thm_GlobalTheory_CompanionTheory_SmallLift_tensor_prop
import Theorems.hex_63.hex_b2.Thm_GlobalTheory_CompanionTheory_SmallLift_flat_osys
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_ce.hex_a4.Thm_GlobalTheory_CechDR_isPullO_pullHO1
import Theorems.hex_0e.hex_bc.Thm_GlobalTheory_CompanionTheory_SmallLift_Bd_add
import Theorems.hex_e0.hex_91.Thm_GlobalTheory_CompanionTheory_SmallLift_bd_exists
import Theorems.hex_a1.hex_03.Thm_GlobalTheory_CompanionTheory_SmallLift_isPullback_second_cohomology_of_eq
import Theorems.hex_cb.hex_b0.Thm_GlobalTheory_CompanionTheory_SmallLift_lift_of_bd
import Theorems.hex_9d.hex_3b.Thm_GlobalTheory_CompanionTheory_SmallLift_res_bij
import Theorems.hex_b7.hex_4b.Thm_GlobalTheory_CompanionTheory_SmallLift_transfer
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_f8.hex_36.Thm_GlobalTheory_FieldModel_isPullback_sq
import Theorems.hex_27.hex_52.Thm_GlobalTheory_FieldModel_sq_fst
import Theorems.hex_db.hex_89.Thm_GlobalTheory_FieldModel_sq_snd
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_68.hex_6a.Thm_GlobalTheory_GrpDescent_isPullback_sq
import Theorems.hex_10.hex_c1.Thm_GlobalTheory_GrpSpread_isPullback_sq
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_65.hex_0b.Thm_GlobalTheory_KeyBasis_transfer
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_43.hex_bd.Thm_GlobalTheory_Reg_ChartInt_transfer
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_10.hex_bb.Thm_GlobalTheory_SS_SpecialCount_transfer
import Theorems.hex_2c.hex_8e.Thm_GlobalTheory_SecLimit_IsBas_transfer
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_SecRingIso_PresMul_transfer
import Theorems.hex_36.hex_db.Thm_GlobalTheory_SharpAdjoint_transfer
import Theorems.hex_1e.hex_73.Thm_GlobalTheory_T_primitive_torsor_class_additive
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_fa.hex_e9.Thm_GlobalTheory_WtBundle_sq_mul
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add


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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallLift
open GlobalTheory.CompanionTheory.SysBC
open GlobalTheory.FieldModel
variable {R : Type} [CommRing R] [IsLocalRing R] {t : R}
namespace GlobalTheory.CompanionTheory.SmallLift
theorem _root_.solution (hD : DescentSt) (hL : LowSt) (hAx : AxOSt) (hNP : NoPrimSt)
    (A : Over (Sp R)) [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A)
    [A.left.IsSeparated] (ht : ∀ x, ¬ IsUnit x → x * t = 0) (h0 : t ≠ 0)
    (A₀ : Over (Sp (R ⧸ Ideal.span {t}))) [GrpObj A₀] (Ak : Over (Sp (IsLocalRing.ResidueField R))) [GrpObj Ak]
    (φ₀ : A₀.left ⟶ A.left) (φk : Ak.left ⟶ A.left)
    (H₀ : IsGrpPullback A₀ A (spMap (algebraMap R (R ⧸ Ideal.span {t}))) φ₀)
    (Hk : IsGrpPullback Ak A (spMap (algebraMap R (IsLocalRing.ResidueField R))) φk)
    (hA₀ : IsAbelianScheme A₀) (hg₀ : SmoothOfRelativeDimension g A₀.hom)
    (hAk : IsAbelianScheme Ak) (hgk : SmoothOfRelativeDimension g Ak.hom) (c' : HO1 A₀.hom) :
    ∃ d, (pullBC H₀.1 (idSys A.left)).coef.pull1 d = (resSys A₀.hom (pullSys H₀.1 (idSys A.left))).pull1 c' := by
  have sepA : IsSeparated A.hom := by have := hA.proper; infer_instance
  have sepA₀ : IsSeparated A₀.hom := by have := hA₀.proper; infer_instance
  have sepAk : IsSeparated Ak.hom := by have := hAk.proper; infer_instance
  have sepY := tensor_prop @IsSeparated A sepA
  have sepY₀ := tensor_prop @IsSeparated A₀ sepA₀
  have sepYk := tensor_prop @IsSeparated Ak sepAk
  haveI : A₀.left.IsSeparated := isSeparated_scheme _ sepA₀
  haveI : Ak.left.IsSeparated := isSeparated_scheme _ sepAk
  haveI : (A ⊗ A).left.IsSeparated := isSeparated_scheme _ sepY
  haveI : (A₀ ⊗ A₀).left.IsSeparated := isSeparated_scheme _ sepY₀
  haveI : (Ak ⊗ Ak).left.IsSeparated := isSeparated_scheme _ sepYk
  haveI smA : Smooth A.hom := hA.smooth
  haveI smY : Smooth (A ⊗ A).hom := tensor_prop @Smooth A smA
  have hY₀ := isPullback_sq H₀.1
  have hYk := isPullback_sq Hk.1

  have haX := exA_of_bc t (pullBC H₀.1 (idSys A.left))
  have hbX := exB_of_bc ht h0 (pullBC Hk.1 (idSys A.left)) (flat_osys A.hom _)
  have haY := exA_of_bc t (pullBC hY₀ (idSys (A ⊗ A).left))
  have hbY := exB_of_bc ht h0 (pullBC hYk (idSys (A ⊗ A).left)) (flat_osys (A ⊗ A).hom _)
  have haP : ∀ f : (A ⊗ A).left ⟶ A.left, ExA (pullBC hY₀ (pairSys f)) t := fun f ↦ exA_of_bc t _
  have hbP : ∀ f : (A ⊗ A).left ⟶ A.left, ExB (pullBC hYk (pairSys f)) t := fun f ↦
    exB_of_bc ht h0 _ (flat_osys (A ⊗ A).hom _)

  obtain ⟨z, Bz⟩ := bd_exists haX hbX ((resSys A₀.hom (pullSys H₀.1 (idSys A.left))).pull1 c')

  have pm := isPullO_pullHO1 (wOver (fst A₀ A₀ * snd A₀ A₀)) c'
  have pp := isPullO_pullHO1 (wOver (fst A₀ A₀)) c'
  have pq := isPullO_pullHO1 (wOver (snd A₀ A₀)) c'
  have prim := GlobalTheory.T.primitive_torsor_class_additive hD hL hAx _ A₀ g hA₀ hg₀ c' _ _ _ pm pp pq
  obtain ⟨yp, Bp⟩ := bd_exists haY hbY ((resSys (A₀ ⊗ A₀).hom (pullSys hY₀ (idSys (A ⊗ A).left))).pull1
    (pullHO1 (wOver (fst A₀ A₀)) c'))
  obtain ⟨yq, Bq⟩ := bd_exists haY hbY ((resSys (A₀ ⊗ A₀).hom (pullSys hY₀ (idSys (A ⊗ A).left))).pull1
    (pullHO1 (wOver (snd A₀ A₀)) c'))
  have Bm : Bd (pullBC hY₀ (idSys (A ⊗ A).left)) (pullBC hYk (idSys (A ⊗ A).left)) t
      ((resSys (A₀ ⊗ A₀).hom (pullSys hY₀ (idSys (A ⊗ A).left))).pull1
        (pullHO1 (wOver (fst A₀ A₀ * snd A₀ A₀)) c')) (yp + yq) := by
    rw [prim, map_add]
    exact Bp.add Bq
  have tp := transfer (wOver (fst A A)) H₀.1 hY₀ (sq_fst H₀.1.w) (wOver (fst A₀ A₀)) Hk.1 hYk (sq_fst Hk.1.w)
    (wOver (fst Ak Ak)) (haP _) (hbP _) pp Bz Bp
  have tq := transfer (wOver (snd A A)) H₀.1 hY₀ (sq_snd H₀.1.w) (wOver (snd A₀ A₀)) Hk.1 hYk (sq_snd Hk.1.w)
    (wOver (snd Ak Ak)) (haP _) (hbP _) pq Bz Bq
  have tm := transfer (wOver (fst A A * snd A A)) H₀.1 hY₀ (sq_mul H₀) (wOver (fst A₀ A₀ * snd A₀ A₀)) Hk.1 hYk
    (sq_mul Hk) (wOver (fst Ak Ak * snd Ak Ak)) (haP _) (hbP _) pm Bz Bm

  obtain ⟨z', hz⟩ := (res_bij hD hL Ak.hom sepAk (pullSys Hk.1 (idSys A.left))).2.2 z
  obtain ⟨yp', hyp⟩ := (res_bij hD hL (Ak ⊗ Ak).hom sepYk (pullSys hYk (idSys (A ⊗ A).left))).2.2 yp
  obtain ⟨yq', hyq⟩ := (res_bij hD hL (Ak ⊗ Ak).hom sepYk (pullSys hYk (idSys (A ⊗ A).left))).2.2 yq
  have Np : IsPullbackH2Structure (wOver (fst Ak Ak)) z' yp' :=
    isPullback_second_cohomology_of_eq hD hL sepYk Hk.1 hYk (sq_fst Hk.1.w) _ (by rw [hz, hyp]; exact tp)
  have Nq : IsPullbackH2Structure (wOver (snd Ak Ak)) z' yq' :=
    isPullback_second_cohomology_of_eq hD hL sepYk Hk.1 hYk (sq_snd Hk.1.w) _ (by rw [hz, hyq]; exact tq)
  have Nm : IsPullbackH2Structure (wOver (fst Ak Ak * snd Ak Ak)) z' (yp' + yq') :=
    isPullback_second_cohomology_of_eq hD hL sepYk Hk.1 hYk (sq_mul Hk) _ (by rw [hz, map_add, hyp, hyq]; exact tm)
  have zero : z' = 0 := hNP _ Ak g hAk hgk (Field.toIsField _) z' _ _ _ Nm Np Nq rfl
  rw [zero, map_zero] at hz
  rw [← hz] at Bz
  exact lift_of_bd haX hbX Bz
end GlobalTheory.CompanionTheory.SmallLift

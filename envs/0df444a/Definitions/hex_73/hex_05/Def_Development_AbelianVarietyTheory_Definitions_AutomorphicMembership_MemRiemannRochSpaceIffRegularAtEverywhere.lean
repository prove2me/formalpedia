-- Prove2me | Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T08:30:17.161245+00:00
-- url     : https://prove2.me/theorems/73054b49-7d2b-5237-998c-c64a862f3640
-- title:
--   Mem Riemann Roch Space Iff Regular At Everywhere
-- statement:
--   Definitions and structural lemmas for Mem Riemann Roch Space Iff Regular At Everywhere, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_46.hex_58.Thm_GlobalTheory_Adelic_geometricallyConnected_pspace
import Theorems.hex_2a.hex_b9.Thm_GlobalTheory_Adelic_projSys_eq_of_sameImage
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_71.hex_f3.Thm_GlobalTheory_Adelic_smoothOfRelativeDimension_pspace
import Theorems.hex_91.hex_8b.Thm_GlobalTheory_Cartier_CartierDiv_Eff_eq_zero
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_Cartier_CartierDiv_VanishesOn_eq_zero
import Theorems.hex_74.hex_dd.Thm_GlobalTheory_Cartier_CartierDiv_contracts_of_constant
import Theorems.hex_e1.hex_1c.Thm_GlobalTheory_Cartier_CartierDiv_eff_zero
import Theorems.hex_9d.hex_2e.Thm_GlobalTheory_Cartier_CartierDiv_generatesAt_zero_iff
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_db.hex_4e.Thm_GlobalTheory_Cartier_Presents_basePointFree_iff
import Theorems.hex_a9.hex_27.Thm_GlobalTheory_Cartier_Presents_noContract_iff
import Theorems.hex_83.hex_b5.Thm_GlobalTheory_Cartier_Presents_toPic_eq
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_6e.hex_62.Thm_GlobalTheory_Cartier_frameRat_self
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_1c.hex_18.Thm_GlobalTheory_Cartier_presents_ofLB
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_CechPic_cls_dual
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_99.hex_6a.Thm_GlobalTheory_FieldChangeInter_hdim_pull
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_IsAmpleLB_not_isNef_dual
import Theorems.hex_a1.hex_48.Thm_GlobalTheory_IsAmpleLB_pull_of_isClosedImmersion
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_IsBig_of_cls_eq
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_19.Thm_GlobalTheory_IsNef_of_cls_eq
import Theorems.hex_fc.hex_5a.Thm_GlobalTheory_IsNef_pull_of_isClosedImmersion
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_IsPsEff_of_cls_eq
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d1.hex_19.Thm_GlobalTheory_ProjSpace_basicOpen_formOn
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_9e.hex_19.Thm_GlobalTheory_SmoothDim_ringKrullDim_affineOpen
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_59.hex_60.Thm_GlobalTheory_Twist_basicOpen_zfun
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_a1.hex_95.Thm_GlobalTheory_geometricallyIntegral_of_smooth
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_55.hex_0c.Thm_GlobalTheory_isNef_triv
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_57.hex_43.Thm_GlobalTheory_lineBundleGlobalSectionsDim_congr_picardClass
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_bc.hex_46.Thm_GlobalTheory_topologicalKrullDim_le_of_forall_exists_isOpen
import Theorems.hex_72.hex_0a.Thm_P2M_GlobalTheory_Adelic_projSys_algebra__eq_ad6fee4cbd79
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
namespace GlobalTheory.ProjVar
structure Var (F : Type) [Field F] : Type where

  N : ℕ

  I : (PSpace F N).IdealSheafData

  dim : ℕ

  smooth : SmoothOfRelativeDimension dim (I.subschemeι ≫ PSpace.str F N)

  geomIntegral : GeometricallyIntegral (I.subschemeι ≫ PSpace.str F N)
namespace Var
variable {F : Type} [Field F] (Y : Var F)
def X : Scheme.{0} := Y.I.subscheme
def ι : Y.X ⟶ PSpace F Y.N := Y.I.subschemeι
def str : Y.X ⟶ Sp F := Y.ι ≫ PSpace.str F Y.N
instance isClosedImmersion_ι : IsClosedImmersion Y.ι :=
  inferInstanceAs (IsClosedImmersion Y.I.subschemeι)
instance smooth_str : SmoothOfRelativeDimension Y.dim Y.str := Y.smooth
instance geometricallyIntegral_str : GeometricallyIntegral Y.str := Y.geomIntegral
instance geometricallyConnected_str : GeometricallyConnected Y.str :=
  ⟨fun _ _ y _ fst snd h =>
    have := GeometricallyIntegral.geometrically_isIntegral (f := Y.str) y fst snd h
    inferInstance⟩
instance isIntegral_X : IsIntegral Y.X := GeometricallyIntegral.isIntegral_of_subsingleton Y.str
theorem isProjOver : IsProjOver Y.str := ⟨Y.N, Y.ι, inferInstance, rfl⟩
instance isProper_str : IsProper Y.str :=
  have := Geo.Tor.isProper_str F Y.N
  inferInstanceAs (IsProper (Y.ι ≫ PSpace.str F Y.N))
theorem topologicalKrullDim_eq : topologicalKrullDim Y.X = Y.dim := by
  have hc (U : Y.X.Opens) (hU : IsAffineOpen U) (h : (U : Set Y.X).Nonempty) :
      topologicalKrullDim (U : Set Y.X) = Y.dim := by
    rw [topologicalKrullDim_eq_of_isEmbedding hU.fromSpec.isOpenEmbedding.isEmbedding
      hU.range_fromSpec]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Γ(Y.X, U))).trans
      (SmoothDim.ringKrullDim_affineOpen F _ Y.str _ inferInstance U hU h)
  refine le_antisymm (topologicalKrullDim_le_of_forall_exists_isOpen fun x => ?_) ?_
  · obtain ⟨U, hU, hx, -⟩ := Opens.isBasis_iff_nbhd.1 Y.X.isBasis_affineOpens (Opens.mem_top x)
    exact ⟨U, U.isOpen, hx, (hc U hU ⟨x, hx⟩).le⟩
  · obtain ⟨U, hU, hx, -⟩ := Opens.isBasis_iff_nbhd.1 Y.X.isBasis_affineOpens
      (Opens.mem_top (genericPoint Y.X))
    exact (hc U hU ⟨_, hx⟩).ge.trans (topologicalKrullDim_subspace_le _ _)
attribute [local instance] MvPolynomial.gradedAlgebra in

def coneIdeal : Ideal (MvPolynomial (Fin (Y.N + 1)) F) :=
  (show ProjectiveSpectrum (ProjSpace.grading F Y.N) from
    Y.ι (genericPoint Y.X)).asHomogeneousIdeal.toIdeal
section OfImmersion
variable {Z : Scheme.{0}} {N : ℕ} (i : Z ⟶ PSpace F N) [IsClosedImmersion i] (d : ℕ)
  [SmoothOfRelativeDimension d (i ≫ PSpace.str F N)] [GeometricallyIntegral (i ≫ PSpace.str F N)]
omit [SmoothOfRelativeDimension d (i ≫ PSpace.str F N)]
  [GeometricallyIntegral (i ≫ PSpace.str F N)] in

theorem subschemeι_ker : i.ker.subschemeι = inv i.toImage ≫ i := by
  rw [IsIso.eq_inv_comp]; exact i.toImage_imageι
def ofClosedImmersion : Var F where
  N := N
  I := i.ker
  dim := d
  smooth := by
    rw [subschemeι_ker, Category.assoc]
    have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} d
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
      (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩) ‹_›
  geomIntegral := by
    rw [subschemeι_ker, Category.assoc]
    exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩) ‹_›
def isoOfClosedImmersion : Z ≅ (ofClosedImmersion i d).X :=
  show Z ≅ i.image from asIso i.toImage
theorem isoOfClosedImmersion_ι :
    (isoOfClosedImmersion i d).hom ≫ (ofClosedImmersion i d).ι = i := i.toImage_imageι
end OfImmersion
instance algebraΓ : Algebra F Γ(Y.X, ⊤) := algebraΓOfHom Y.str
theorem algebraMap_Γ (a : F) :
    algebraMap F Γ(Y.X, ⊤) a = Y.str.appTop ((Scheme.ΓSpecIso (.of F)).inv a) := rfl
abbrev Fn : Type := Y.X.functionField
instance algebraFn : Algebra F Y.Fn := (Cartier.constFn Y.str).toAlgebra
instance isScalarTower_Fn : IsScalarTower F Γ(Y.X, ⊤) Y.Fn :=
  .of_algebraMap_eq fun a => congrArg (fnOf ⊤ trivial) (LB.resG_self (X := Y.X) le_top _)
theorem regAt_algebraMap (x : Y.X) (a : F) : RegAt x (algebraMap F Y.Fn a) :=
  regAt_fnOf (U := ⊤) trivial trivial _
abbrev Dv : Type := CartierDiv Y.X
def Eff (Δ : Y.Dv) : Prop := Δ.Eff
def H0 (Δ : Y.Dv) : Submodule F Y.Fn := Δ.sections.restrictScalars F
variable {Y} in

theorem mem_riemannRochSpace_iff_regularAt_everywhere {Δ : Y.Dv} {f : Y.Fn} : f ∈ Y.H0 Δ ↔ ∀ x, Δ.RegularAt x f := mem_sections
variable {Y} in

theorem eff_iff_one_mem {Δ : Y.Dv} : Y.Eff Δ ↔ (1 : Y.Fn) ∈ Y.H0 Δ := mem_riemannRochSpace_iff_regularAt_everywhere.symm
theorem eff_zero : Y.Eff 0 := CartierDiv.eff_zero
abbrev lb (Δ : Y.Dv) : LB Y.X := toLB Δ
variable {Y} in

def cohEquiv {Δ : Y.Dv} {L : LB Y.X} {r : L.ι → Y.Fnˣ} (h : Presents Δ L r) :
    coh (twist (structureModule Y.X) L) 0 ≃ₗ[F] Y.H0 Δ :=
  ((cohZeroTwistEquiv L).trans h.secEquiv).restrictScalars F
variable {Y} in

theorem finrank_sections_projectiveLine {Δ : Y.Dv} {L : LB Y.X} {r : L.ι → Y.Fnˣ} (h : Presents Δ L r) :
    Module.finrank F (Y.H0 Δ) = lbH0 F L := (cohEquiv h).finrank_eq.symm
instance finiteDimensional_riemannRochSpace (Δ : Y.Dv) : FiniteDimensional F (Y.H0 Δ) :=
  have := finite_coh_zero_twist_of_isProjOver Y.algebraMap_Γ Y.isProjOver (isLB_toLB Δ)
  .equiv (cohEquiv (presents_toLB Δ))
def omega0 : RatForms Y.str Y.dim := baseForm Y.str Y.dim
def KY : Y.Dv := canonical Y.str Y.dim
abbrev Cl : Type := Closeds Y.X
def properCl (Z : Y.Cl) : Prop := Z ≠ ⊤
def subCl (Z Z' : Y.Cl) : Prop := Z ≤ Z'
def supp (Δ : Y.Dv) : Y.Cl := Δ.supp
def bpf (Δ : Y.Dv) (V : Set Y.Fn) : Prop := Δ.BasePointFree V
def vanishOn (Δ : Y.Dv) (f : Y.Fn) (Z : Y.Cl) : Prop := Δ.VanishesOn f Z
def phiBir (Δ : Y.Dv) (V : Set Y.Fn) : Prop := Δ.Birational F V
def phiNoContr (Δ : Y.Dv) (V : Set Y.Fn) (bd : Y.Cl) : Prop := Δ.NoContract F V bd
theorem isCompleteCurve_iff (Z : Y.Cl) : IsCompleteCurve F Z ↔
    IsIrreducible (Z : Set Y.X) ∧ topologicalKrullDim (Z : Set Y.X) = 1 :=
  GlobalTheory.isCompleteCurve_iff Y.algebraMap_Γ
abbrev sysOf {L : LB Y.X} (hL : L.IsLB) {n : ℕ} (s : Fin n → L.Sec) : LinSys F where
  Y := Y.X
  str := Y.str
  D := Y.dim
  L := L
  isLB := hL
  N := n
  b := s
variable {Y} in

def sec {Δ : Y.Dv} (f : Y.H0 Δ) : (Y.lb Δ).Sec := (presents_toLB Δ).secEquiv.symm ⟨f.1, f.2⟩
variable {Y} in

@[simp] theorem rat_sec {Δ : Y.Dv} (f : Y.H0 Δ) : (presents_toLB Δ).rat (sec f) = f :=
  congrArg Subtype.val ((presents_toLB Δ).secEquiv.apply_symm_apply ⟨f.1, f.2⟩)
section LinSys
variable {Δ : Y.Dv} {n : ℕ} (b : Fin n → Y.H0 Δ)
abbrev linSys : LinSys F := Y.sysOf (isLB_toLB Δ) fun j => sec (b j)
end LinSys
section Hyperplane
open ProjSpace
abbrev O1 : LB Y.X := (ProjSpace.O1 F Y.N).pull Y.ι
theorem isLineBundle_twistingSheafOne : Y.O1.IsLB := LB.isLB_pull (O1_isLB F Y.N) _
theorem isAmple_projective_O_one : IsAmpleLB Y.O1 :=
  (GlobalTheory.isAmple_projective_O_one F Y.N).pull_of_isClosedImmersion _
def coordSec (j : Fin (Y.N + 1)) : Y.O1.Sec := secPull (coord F Y.N j) Y.ι
theorem nonzeroLocus_coordSec (j : Fin (Y.N + 1)) :
    nonzeroLocus (Y.coordSec j) = Y.ι ⁻¹ᵁ chart F Y.N j := by
  rw [coordSec, nonzeroLocus_secPull, nonzeroLocus_coord]
  rfl
abbrev coordSys : LinSys F := Y.sysOf Y.isLineBundle_twistingSheafOne Y.coordSec
def idx (i : Fin (Y.N + 1)) : Y.O1.ι := fun _ => i
theorem twistingSheafOne_chart_eq_preimage_standardChart (i : Fin (Y.N + 1)) : Y.O1.U (Y.idx i) = Y.ι ⁻¹ᵁ chart F Y.N i :=
  LB.pull_U (L := ProjSpace.O1 F Y.N) Y.ι (Y.idx i)
def chartHom (i : Fin (Y.N + 1)) :
    Γ(PSpace F Y.N, chart F Y.N i) →+* Γ(Y.X, Y.O1.U (Y.idx i)) :=
  (Y.ι.appLE _ _ (Y.twistingSheafOne_chart_eq_preimage_standardChart i).le).hom
theorem chartEval_coordSec (i : Fin (Y.N + 1)) (g : MvPolynomial (Fin (Y.N + 1)) F) :
    Twist.chartEval F Y.coordSec (Y.idx i) le_rfl g = Y.chartHom i (aeval (ratio F Y.N i) g) := by
  rw [Twist.chartEval, aeval_def, ← coe_eval₂Hom, map_eval₂Hom]
  congr 2
  · refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, ← resG_algebraMap le_top, chartHom, LB.appLE_resG,
      algebraMap_top_eq]
    rfl
  · exact funext fun l => LB.resG_self _ _
attribute [local instance] MvPolynomial.gradedAlgebra in

theorem mem_nonzeroLocus_form {d : ℕ} {g : MvPolynomial (Fin (Y.N + 1)) F} (hg : g.IsHomogeneous d)
    (y : Y.X) : y ∈ nonzeroLocus (Y.coordSys.form hg) ↔
      Y.ι y ∈ Proj.basicOpen (grading F Y.N) g := by
  obtain ⟨i, hi⟩ := exists_mem_chart F Y.N (Y.ι y)
  have hj : y ∈ Y.O1.U (Y.idx i) := (Y.twistingSheafOne_chart_eq_preimage_standardChart i).ge hi
  have e := Twist.basicOpen_zfun (Y.coordSys.form hg) (Y.idx i)
  rw [LinSys.form, Twist.zfun_formSec, chartEval_coordSec, ← formOn_eq_aeval hg] at e
  replace e := (Scheme.basicOpen_appLE Y.ι _ _ (Y.twistingSheafOne_chart_eq_preimage_standardChart i).le _).symm.trans e
  rw [basicOpen_formOn] at e
  exact ⟨fun h => (e.ge ⟨hj, h⟩).2.2, fun h => (e.le ⟨hj, hi, h⟩).2⟩
theorem basePointFree_coordSys : Y.coordSys.BasePointFree := eq_top_iff.2 fun y _ =>
  have ⟨j, hj⟩ := exists_mem_chart F Y.N (Y.ι y)
  Opens.mem_iSup.2 ⟨j, (Y.nonzeroLocus_coordSec j).ge hj⟩
attribute [local instance] MvPolynomial.gradedAlgebra in

theorem eq_of_sameImage {y y' : Y.X} (h : Y.coordSys.SameImage y y') : y = y' := by
  refine Y.ι.isClosedEmbedding.injective
    (ProjectiveSpectrum.ext (HomogeneousIdeal.ext' fun d g hg => ?_))
  replace hg : g.IsHomogeneous d := hg
  have := h d g hg
  rw [mem_nonzeroLocus_form, mem_nonzeroLocus_form] at this
  exact not_iff_not.1 this
theorem noContract_coordSys (bd : Set Y.X) : Y.coordSys.NoContract bd := fun C _ _ hC _ h => by
  have : Subsingleton C := ⟨fun a b => Subtype.ext (Y.eq_of_sameImage (h _ a.2 _ b.2))⟩
  have := topologicalKrullDim_zero_of_discreteTopology C
  rw [hC] at this
  exact absurd this (by decide)
variable {i : Fin (Y.N + 1)} (hi : Y.ι (genericPoint Y.X) ∈ chart F Y.N i)
include hi in

theorem genericPoint_mem_twistingSheafOne_chart : genericPoint Y.X ∈ Y.O1.U (Y.idx i) := (Y.twistingSheafOne_chart_eq_preimage_standardChart i).ge hi
def hyp : Y.Dv := ofLB Y.isLineBundle_twistingSheafOne (Y.idx i) (Y.genericPoint_mem_twistingSheafOne_chart hi)
theorem presents_hyp : Presents (Y.hyp hi) Y.O1 (frameRat _ (Y.idx i) (Y.genericPoint_mem_twistingSheafOne_chart hi)) :=
  presents_ofLB _ _ _
def coordFn (j : Fin (Y.N + 1)) : Y.Fn := (Y.presents_hyp hi).rat (Y.coordSec j)
theorem aeval_coordFn (g : MvPolynomial (Fin (Y.N + 1)) F) : aeval (Y.coordFn hi) g =
    fnOf _ (Y.genericPoint_mem_twistingSheafOne_chart hi) (Y.chartHom i (aeval (ratio F Y.N i) g)) := by
  rw [← Y.chartEval_coordSec i, Twist.chartEval, map_eval₂Hom, aeval_def, coe_eval₂Hom]
  congr 1
  · exact RingHom.ext fun a => (IsScalarTower.algebraMap_apply F Γ(Y.X, ⊤) _ a).trans
      (fnOf_resG le_top _ _).symm
  · funext j
    rw [LB.resG_self, ← (Y.presents_hyp hi).rat_mul, frameRat_self Y.isLineBundle_twistingSheafOne, Units.val_one, mul_one,
      coordFn]
theorem coordFn_self : Y.coordFn hi i = 1 := by
  have := Y.aeval_coordFn hi (MvPolynomial.X i)
  rwa [aeval_X, aeval_X, ratio, ratioOn_self, map_one, map_one] at this
theorem coordFn_mem (j : Fin (Y.N + 1)) : Y.coordFn hi j ∈ Y.H0 (Y.hyp hi) :=
  (Y.presents_hyp hi).rat_mem _
theorem eff_hyp : Y.Eff (Y.hyp hi) := eff_iff_one_mem.2 (Y.coordFn_self hi ▸ Y.coordFn_mem hi i)
theorem bpf_hyp : Y.bpf (Y.hyp hi) (Set.range (Y.coordFn hi)) :=
  (Presents.basePointFree_iff (S := Y.coordSys) (Y.presents_hyp hi)).2 Y.basePointFree_coordSys
theorem phiNoContr_hyp (bd : Y.Cl) : Y.phiNoContr (Y.hyp hi) (Set.range (Y.coordFn hi)) bd :=
  (Presents.noContract_iff (S := Y.coordSys) (Y.presents_hyp hi) Y.basePointFree_coordSys _).2
    (Y.noContract_coordSys _)
end Hyperplane
theorem not_phiNoContr_of_constant (h : Y.dim = 1) {Δ : Y.Dv} {V : Set Y.Fn}
    (hV : ∀ f ∈ V, f ∈ Set.range (algebraMap F Y.Fn)) : ¬ Y.phiNoContr Δ V ⊥ := fun c =>
  c.2 Set.univ isClosed_univ (IrreducibleSpace.isIrreducible_univ _)
    ((topologicalKrullDim_eq_of_isEmbedding Topology.IsEmbedding.id Set.range_id).trans
      (Y.topologicalKrullDim_eq.trans (by rw [h]; rfl)))
    (Set.disjoint_empty _) (contracts_of_constant Y.regAt_algebraMap hV _)
end Var
def RiemannRochFinite (F : Type) [Field F] : Prop :=
  ∀ (Y : Var F) (Δ : Y.Dv), FiniteDimensional F (Y.H0 Δ)
section Proj
open ProjSpace
variable (F : Type) [Field F] (n : ℕ)
instance smooth_id_str : SmoothOfRelativeDimension n (𝟙 _ ≫ PSpace.str F n) := by
  rw [Category.id_comp]; exact smoothOfRelativeDimension_pspace F n
instance geometricallyIntegral_id_str : GeometricallyIntegral (𝟙 _ ≫ PSpace.str F n) := by
  have := SmoothOfRelativeDimension.smooth n (𝟙 _ ≫ PSpace.str F n)
  have : GeometricallyConnected (𝟙 _ ≫ PSpace.str F n) := by
    rw [Category.id_comp]; exact geometricallyConnected_pspace F n
  exact geometricallyIntegral_of_smooth _
def proj : Var F := Var.ofClosedImmersion (𝟙 (PSpace F n)) n
instance : Inhabited (Var F) := ⟨proj F 0⟩
instance isIso_proj_ι : IsIso (proj F n).ι :=
  have : IsIso ((Var.isoOfClosedImmersion (𝟙 (PSpace F n)) n).hom ≫ (proj F n).ι) :=
    (Var.isoOfClosedImmersion_ι (𝟙 (PSpace F n)) n).symm ▸ inferInstanceAs (IsIso (𝟙 _))
  IsIso.of_isIso_comp_left (Var.isoOfClosedImmersion (𝟙 (PSpace F n)) n).hom _
theorem proj_gen_mem (i : Fin (n + 1)) :
    (proj F n).ι (genericPoint (proj F n).X) ∈ chart F n i :=
  have h : genericPoint (PSpace F (proj F n).N) ∈ chart F n i := gen_mem (projSys.gen_mem F n i)
  (genericPoint_eq_of_isOpenImmersion (proj F n).ι).symm ▸ h
def projHyp : (proj F n).Dv := (proj F n).hyp (proj_gen_mem F n 0)
theorem finrank_riemannRoch_hyperplane : Module.finrank F ((proj F n).H0 (projHyp F n)) = n + 1 := by
  have := Geo.Tor.isProper_str F n
  have H : IsPullback (proj F n).ι (proj F n).str (PSpace.str F n)
      (Spec.map (CommRingCat.ofHom (algebraMap F F))) := by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap F F)) = 𝟙 _ from Spec.map_id _]
    exact IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have h := FieldChangeInter.hdim_pull (f := PSpace.str F n) H (O1_isLB F n) 0
  refine (Var.finrank_sections_projectiveLine ((proj F n).presents_hyp _)).trans (h.trans ?_)
  have e := sectionDim_twistingSheaf_pow F n 1
  rw [lineBundleGlobalSectionsDim_congr_picardClass (isLB_lbPow (O1_isLB F n) 1) (O1_isLB F n)
    (by rw [cls_lbPow (O1_isLB F n), one_nsmul]), add_comm, Nat.choose_succ_self_right,
    ← projSys.algebraΓ_eq] at e
  exact e
theorem exists_nonconstant_line : ∃ f ∈ (proj F 1).H0 (projHyp F 1),
    f ∉ Set.range (algebraMap F (proj F 1).Fn) := by
  by_contra! h
  exact (proj F 1).not_phiNoContr_of_constant rfl
    (fun f hf => h f (((proj F 1).bpf_hyp _).mem f hf))
    ((proj F 1).phiNoContr_hyp (proj_gen_mem F 1 0) ⊥)
example : Module.finrank F ((proj F 1).H0 (projHyp F 1)) = 2 := finrank_riemannRoch_hyperplane F 1
example : (proj F 1).Eff (projHyp F 1) ∧ projHyp F 1 ≠ 0 ∧ ¬ (proj F 1).Eff (-projHyp F 1) := by
  have h : projHyp F 1 ≠ 0 := fun e => by
    have h₁ := ((proj F 1).presents_hyp (proj_gen_mem F 1 0)).toPic_eq
    have hA := (proj F 1).isAmple_projective_O_one
    refine hA.not_isNef_dual (k := F) (((proj F 1).isCompleteCurve_iff ⊤).2
      ⟨IrreducibleSpace.isIrreducible_univ _,
        (topologicalKrullDim_eq_of_isEmbedding Topology.IsEmbedding.id Set.range_id).trans
          (proj F 1).topologicalKrullDim_eq⟩)
      ((isNef_triv F _).of_cls_eq (isLB_dual hA.isLB) ?_)
    rw [cls_dual hA.isLB, ← h₁, show (proj F 1).hyp (proj_gen_mem F 1 0) = 0 from e, map_zero,
      neg_zero]
    rfl
  exact ⟨(proj F 1).eff_hyp _, h, fun h' => h (CartierDiv.Eff.eq_zero ((proj F 1).eff_hyp _) h')⟩
example : (proj F 1).bpf 0 {1} ∧ ¬ (proj F 1).phiBir 0 {1} ∧ ¬ (proj F 1).phiNoContr 0 {1} ⊥ := by
  refine ⟨⟨?_, fun x => ⟨1, rfl, generatesAt_zero_iff.2 (unitAt_one x)⟩⟩, fun h => ?_,
    (proj F 1).not_phiNoContr_of_constant rfl ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff.1 hf]
    exact mem_sections.2 CartierDiv.eff_zero
  · obtain ⟨f, -, hf⟩ := exists_nonconstant_line F
    have hle : ratioField F ({1} : Set (proj F 1).Fn) ≤ ⊥ := IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨f, hf, g, hg, -, rfl⟩
      rw [Set.mem_singleton_iff.1 hf, Set.mem_singleton_iff.1 hg, div_one]
      exact one_mem _)
    exact hf (IntermediateField.mem_bot.1 (hle (h.ratioField_eq.ge trivial)))
  · exact fun f hf => ⟨1, (map_one _).trans (Set.mem_singleton_iff.1 hf).symm⟩
end Proj
end GlobalTheory.ProjVar



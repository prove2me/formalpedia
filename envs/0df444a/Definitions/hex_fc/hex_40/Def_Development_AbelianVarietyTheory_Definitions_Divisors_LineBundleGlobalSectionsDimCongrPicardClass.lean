-- Prove2me | Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:05:41.932967+00:00
-- url     : https://prove2.me/theorems/fc40f337-090b-587a-b2aa-1210a69dd290
-- title:
--   Line Bundle Global Sections Dim Congr Picard Class
-- statement:
--   Definitions and structural lemmas for Line Bundle Global Sections Dim Congr Picard Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LineBundleGlobalSectionsDimCongrPicardClass.lean

import Mathlib
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_0e.hex_b7.Thm_GlobalTheory_DiffVanish_interNum_cons_of_cls_eq_add
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_48.hex_69.Thm_GlobalTheory_FiniteCohTwists_finiteCoh
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_60.hex_1d.Thm_GlobalTheory_IsAmpleLB_diffVanish_chiPic_of_isProper
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_c2.hex_8f.Thm_GlobalTheory_IsAmpleLB_exists_isGenerated_pow
import Theorems.hex_36.hex_68.Thm_GlobalTheory_IsAmpleLB_finiteCohTwists
import Theorems.hex_a1.hex_48.Thm_GlobalTheory_IsAmpleLB_pull_of_isClosedImmersion
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_95.hex_e4.Thm_GlobalTheory_ProjCoh_chi_sheafO
import Theorems.hex_eb.hex_d1.Thm_GlobalTheory_ProjCoh_subsingleton_coh_of_neg_le
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_ProjSpace_IsCoordFamily_exists_mem
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_3e.hex_e7.Thm_GlobalTheory_ProjSpace_algebraMap_sections_eq
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_68.hex_30.Thm_GlobalTheory_QCoh_germ_support_bijective
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_36.hex_e3.Thm_GlobalTheory_QCoh_isClosed_singleton_of_suppDim_le_zero
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_ReducedSubgroup_isReduced_subscheme_vanishingIdeal
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_68.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_injective_of_mono
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_53.hex_5c.Thm_GlobalTheory_Twist_assPoints_twist
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_47.hex_2f.Thm_GlobalTheory_appTop_algebraMap_along
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_basicOpen_le_nonzeroLocus
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_e9.hex_3e.Thm_GlobalTheory_chi_eq_hdim_zero_of_suppDim_le_zero
import Theorems.hex_77.hex_98.Thm_GlobalTheory_cls_triv
import Theorems.hex_0e.hex_5c.Thm_GlobalTheory_cohOn_map_zero_injective_of_mono
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_3c.hex_dc.Thm_GlobalTheory_finite_coh_twist_of_isProjOver
import Theorems.hex_21.hex_18.Thm_GlobalTheory_hdim_eq_zero_iff
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_71.hex_a0.Thm_GlobalTheory_interNum_cons_eq_interNum_cut
import Theorems.hex_c6.hex_34.Thm_GlobalTheory_interNum_cons_of_cls_eq_add
import Theorems.hex_ae.hex_1b.Thm_GlobalTheory_interNum_eq_zero_of_cls_eq_zero
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_59.hex_fc.Thm_GlobalTheory_isNoetherian_of_isProjOver
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_5c.hex_4e.Thm_GlobalTheory_mono_cutHom_iff
import Theorems.hex_15.hex_e8.Thm_GlobalTheory_mono_cutHom_structureModule_iff
import Theorems.hex_33.hex_ab.Thm_GlobalTheory_mono_secHom_iff
import Theorems.hex_ea.hex_ed.Thm_GlobalTheory_nonempty_twist_iso_of_cls_eq
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_nonzeroLocus_secToPow
import Theorems.hex_d5.hex_87.Thm_GlobalTheory_nonzeroLocus_secZero
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_ae.hex_26.Thm_GlobalTheory_suppDim_cut_le
import Theorems.hex_2e.hex_80.Thm_GlobalTheory_support_cut
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_bc.hex_46.Thm_GlobalTheory_topologicalKrullDim_le_of_forall_exists_isOpen
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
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
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
namespace GlobalTheory
section Defs
variable (k : Type) [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)]
variable (X) in

def strHom : X ⟶ Sp k := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, ⊤)))
abbrev redι (Z : Closeds X) : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ⟶ X :=
  (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
structure IsCompleteCurve (Z : Closeds X) : Prop where

  isIrreducible : IsIrreducible (Z : Set X)

  dim_eq : topologicalKrullDim (Z : Set X) = 1

  isProper : IsProper (redι Z ≫ strHom k X)
structure IsNef (L : LB X) : Prop where

  isLB : L.IsLB

  nonneg : ∀ Z : Closeds X, IsCompleteCurve k Z → 0 ≤ interNumRed k Z ![L]
def lbH0 (L : LB X) : ℕ := hdim k (twist (structureModule X) L) 0
structure IsBig (L : LB X) : Prop where

  isLB : L.IsLB

  finite : ∀ m : ℕ, Module.Finite k (coh (twist (structureModule X) (lbPow L m)) 0)

  growth : ∃ D : ℕ, topologicalKrullDim X = D ∧ ∃ c : ℝ, 0 < c ∧
    ∃ᶠ m : ℕ in atTop, c * (m : ℝ) ^ D ≤ lbH0 k (lbPow L m)
def HasNonzeroSec (L : LB X) : Prop := ∃ s : L.Sec, s ≠ 0
structure IsPsEff (N : LB X) : Prop where

  isLB : N.IsLB

  exists_ample : ∃ A : LB X, IsAmpleLB A ∧
    ∀ m, 1 ≤ m → ∃ r, 1 ≤ r ∧ HasNonzeroSec (lbPow (tens (lbPow N m) A) r)
end Defs
section Str
variable {k : Type} [Field k] {X Y : Scheme.{0}} [Algebra k Γ(X, ⊤)]
theorem strHom_eq {f : X ⟶ Sp k}
    (hf : ∀ r, algebraMap k Γ(X, ⊤) r = f.appTop ((Scheme.ΓSpecIso (.of k)).inv r)) :
    strHom k X = f := by
  have e : CommRingCat.ofHom (algebraMap k Γ(X, ⊤)) = (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop :=
    CommRingCat.hom_ext (RingHom.ext hf)
  rw [strHom, e, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
variable (k X) in

theorem algebraMap_eq_strHom (r : k) :
    algebraMap k Γ(X, ⊤) r = (strHom k X).appTop ((Scheme.ΓSpecIso (.of k)).inv r) := by
  have e : (Scheme.ΓSpecIso (.of k)).inv ≫ (strHom k X).appTop =
      CommRingCat.ofHom (algebraMap k Γ(X, ⊤)) := by
    rw [strHom, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
      Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
  exact (ConcreteCategory.congr_hom e r).symm
theorem comp_strHom [Algebra k Γ(Y, ⊤)] {g : Y ⟶ X}
    (hg : ∀ r : k, g.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r) :
    g ≫ strHom k X = strHom k Y :=
  (strHom_eq fun r => by rw [← hg, algebraMap_eq_strHom k X r]; rfl).symm
theorem range_redι (Z : Closeds X) : Set.range (redι Z) = Z := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
theorem isIntegral_red {Z : Closeds X} (h : IsIrreducible (Z : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  have := ReducedSubgroup.isReduced_subscheme_vanishingIdeal Z
  have he := (redι Z).isClosedEmbedding.isEmbedding
  have : IrreducibleSpace (Set.range (redι Z)) :=
    Subtype.irreducibleSpace ((range_redι Z).symm ▸ h)
  have : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    he.toHomeomorph.irreducibleSpace_iff.2 this
  exact isIntegral_of_irreducibleSpace_of_isReduced _
theorem topologicalKrullDim_red (Z : Closeds X) :
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal Z).subscheme =
      topologicalKrullDim (Z : Set X) :=
  (topologicalKrullDim_eq_of_isEmbedding (redι Z).isClosedEmbedding.isEmbedding
    (range_redι Z)).symm
theorem isCompleteCurve_iff {f : X ⟶ Sp k}
    (hf : ∀ r, algebraMap k Γ(X, ⊤) r = f.appTop ((Scheme.ΓSpecIso (.of k)).inv r)) [IsProper f]
    {Z : Closeds X} :
    IsCompleteCurve k Z ↔ IsIrreducible (Z : Set X) ∧ topologicalKrullDim (Z : Set X) = 1 :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2, by rw [strHom_eq hf]; infer_instance⟩⟩
end Str
section Sections
variable {X Y : Scheme.{0}} {L M N A B : LB X}
theorem exists_sec_of_cls_eq_add (hN : N.IsLB) (hA : A.IsLB) (hB : B.IsLB)
    (e : cls N hN = cls A hA + cls B hB) (s : A.Sec) (t : B.Sec) :
    ∃ u : N.Sec, nonzeroLocus u = nonzeroLocus s ⊓ nonzeroLocus t := by
  have hD := Semi.LB.isLB_div hN hA
  obtain ⟨t', ht'⟩ := exists_sec_nonzeroLocus_eq_of_lbIso hD hB
    ((cls_eq_iff hD hB).1 (by rw [cls_div hN hA, e, add_sub_cancel_left])) t
  obtain ⟨u, hu⟩ := exists_sec_nonzeroLocus_eq_inf_div hA hN t' s
  exact ⟨u, by rw [hu, ht', inf_comm]⟩
theorem sec_ne_zero_of_mem {s : L.Sec} {x : X} (h : x ∈ nonzeroLocus s) : s ≠ 0 := by
  rintro rfl
  exact (nonzeroLocus_secZero (M := L)).le h
theorem sec_ne_zero_iff [IsIntegral X] (s : L.Sec) : s ≠ 0 ↔ genericPoint X ∈ nonzeroLocus s := by
  refine ⟨fun h => ?_, sec_ne_zero_of_mem⟩
  obtain ⟨i, hi⟩ : ∃ i, s.f i ≠ 0 := by
    by_contra! h'
    exact h (DVR.SecOps.sec_ext h')
  have hb : X.basicOpen (s.f i) ≠ ⊥ := fun hb => hi ((basicOpen_eq_bot_iff _).1 hb)
  exact basicOpen_le_nonzeroLocus s i (((genericPoint_spec X).mem_open_set_iff
    (X.basicOpen (s.f i)).isOpen).2 (by simpa using (Opens.ne_bot_iff_nonempty _).1 hb))
theorem hasNonzeroSec_iff [IsIntegral X] :
    HasNonzeroSec L ↔ ∃ s : L.Sec, genericPoint X ∈ nonzeroLocus s :=
  exists_congr sec_ne_zero_iff
def cohZeroTwistEquiv (L : LB X) : coh (twist (structureModule X) L) 0 ≃ₗ[Γ(X, ⊤)] L.Sec :=
  (cohOn.mapIso Γ(X, ⊤) ⊤ 0 (Twist.unitTwistIso L)).trans
    ((coh.zeroEquiv _).trans (LB.globalEquiv L))
theorem hasNonzeroSec_iff_nontrivial :
    HasNonzeroSec L ↔ Nontrivial (coh (twist (structureModule X) L) 0) :=
  (nontrivial_iff_exists_ne (0 : L.Sec)).symm.trans
    (cohZeroTwistEquiv L).toEquiv.nontrivial_congr.symm
theorem HasNonzeroSec.of_cls_eq (h : HasNonzeroSec M) (hL : L.IsLB) (hM : M.IsLB)
    (e : cls L hL = cls M hM) : HasNonzeroSec L := by
  obtain ⟨i⟩ := nonempty_twist_iso_of_cls_eq (structureModule X) hL hM e
  rw [hasNonzeroSec_iff_nontrivial] at h ⊢
  exact (cohOn.mapIso Γ(X, ⊤) ⊤ 0 i).toEquiv.nontrivial_congr.2 h
theorem HasNonzeroSec.of_cls_eq_add [IsIntegral X] (h₁ : HasNonzeroSec A) (h₂ : HasNonzeroSec B)
    (hN : N.IsLB) (hA : A.IsLB) (hB : B.IsLB) (e : cls N hN = cls A hA + cls B hB) :
    HasNonzeroSec N := by
  obtain ⟨s, hs⟩ := hasNonzeroSec_iff.1 h₁
  obtain ⟨t, ht⟩ := hasNonzeroSec_iff.1 h₂
  obtain ⟨u, hu⟩ := exists_sec_of_cls_eq_add hN hA hB e s t
  exact hasNonzeroSec_iff.2 ⟨u, hu.ge ⟨hs, ht⟩⟩
theorem HasNonzeroSec.tens [IsIntegral X] (h₁ : HasNonzeroSec A) (h₂ : HasNonzeroSec B)
    (hA : A.IsLB) (hB : B.IsLB) : HasNonzeroSec (tens A B) :=
  h₁.of_cls_eq_add h₂ (isLB_tens hA hB) hA hB rfl
theorem IsGenerated.hasNonzeroSec [Nonempty X] (h : IsGenerated L) : HasNonzeroSec L :=
  have ⟨s, hs⟩ := h.exists_mem (Classical.arbitrary X)
  ⟨s, sec_ne_zero_of_mem hs⟩
theorem HasNonzeroSec.pow [IsIntegral X] (h : HasNonzeroSec L) (hL : L.IsLB) (n : ℕ) :
    HasNonzeroSec (lbPow L n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (isGenerated_triv X).hasNonzeroSec.of_cls_eq (isLB_lbPow hL 0) (LB.isLB_triv X)
      (by rw [cls_lbPow hL, zero_nsmul, cls_triv])
  · obtain ⟨s, hs⟩ := hasNonzeroSec_iff.1 h
    exact hasNonzeroSec_iff.2 ⟨secToPow s n, (nonzeroLocus_secToPow s hn).ge hs⟩
theorem EffCartierData.hasNonzeroSec [Nonempty X] (D : EffCartierData X) :
    HasNonzeroSec D.lb := by
  obtain ⟨x, hx⟩ := D.dense_nonzeroLocus_canonical.nonempty
  exact ⟨_, sec_ne_zero_of_mem hx⟩
end Sections
section Curve
variable {k : Type} [Field k] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
  [IsProper (strHom k C)] {H L : LB C}
theorem interNum_one_nonneg_of_sec (hH : IsAmpleLB H) (hd : topologicalKrullDim C = 1)
    (hL : L.IsLB) (s : L.Sec) (hs : genericPoint C ∈ nonzeroLocus s) :
    0 ≤ interNum k (structureModule C) ![L] ∧
      (nonzeroLocus s ≠ ⊤ → 0 < interNum k (structureModule C) ![L]) := by
  have hf := algebraMap_eq_strHom k C
  have := isNoetherian_of_isProjOver (hH.isProjOver (strHom k C))
  have := (mono_cutHom_structureModule_iff hL s).2 hs
  have hfin : FiniteCohTwists k (structureModule C) := hH.finiteCohTwists hf _
  have h0 : suppDim (cut (structureModule C) hL s) ≤ 0 :=
    suppDim_cut_le (d := 0) _ hL s (by rw [suppDim_structureModule, hd]; rfl)
  have e : interNum k (structureModule C) ![L] = hdim k (cut (structureModule C) hL s) 0 :=
    (interNum_cons_eq_interNum_cut hL s (P := ![]) isEmptyElim hfin).trans
      ((interNum_of_isEmpty k _ _).trans (chi_eq_hdim_zero_of_suppDim_le_zero k h0))
  refine ⟨e ▸ Nat.cast_nonneg _, fun ht => ?_⟩
  rw [e, Nat.cast_pos, Nat.pos_iff_ne_zero]
  have := (hfin.cut hL s).finiteCoh.finite 0
  intro hz
  rw [hdim_eq_zero_iff] at hz
  have hΓ : Subsingleton Γ(cut (structureModule C) hL s, ⊤) :=
    (coh.zeroEquiv _).toEquiv.subsingleton_congr.1 hz
  have hb := (germ_support_bijective (finite_support_of_suppDim_le_zero h0)
    fun x hx => isClosed_singleton_of_suppDim_le_zero h0 hx).2
  obtain ⟨x, hx⟩ : ∃ x, x ∉ nonzeroLocus s := by
    by_contra! h'
    exact ht (top_le_iff.1 fun x _ => h' x)
  have hx' : x ∈ support (cut (structureModule C) hL s) := by
    rw [support_cut, support_structureModule]
    exact ⟨trivial, hx⟩
  have hs' := hb.subsingleton
  have hn : Nontrivial ((cut (structureModule C) hL s).presheaf.stalk x :) := hx'
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : ((cut (structureModule C) hL s).presheaf.stalk x :))
  have := congrFun (hs'.elim (Pi.single (⟨x, hx'⟩ : support _) a) 0) ⟨x, hx'⟩
  rw [Pi.single_eq_same] at this
  exact ha this
omit [IsIntegral C] in

theorem interNum_one_of_cls_eq_add (hH : IsAmpleLB H) (hd : topologicalKrullDim C = 1)
    {A B : LB C} (hL : L.IsLB) (hA : A.IsLB) (hB : B.IsLB) (e : cls L hL = cls A hA + cls B hB) :
    interNum k (structureModule C) ![L] =
      interNum k (structureModule C) ![A] + interNum k (structureModule C) ![B] := by
  have := isNoetherian_of_isProjOver (hH.isProjOver (strHom k C))
  exact (hH.diffVanish_chiPic_of_isProper (algebraMap_eq_strHom k C) (structureModule C) (d := 1)
    (by rw [suppDim_structureModule, hd]; rfl)).interNum_cons_of_cls_eq_add le_rfl (P := ![])
      isEmptyElim hL hA hB e
end Curve
section Degree
variable {k : Type} [Field k] {X Y : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L M N A B : LB X}
  {Z : Closeds X}
theorem isLB_vecOne (hL : L.IsLB) : ∀ i, ((![L] : Fin 1 → LB X) i).IsLB :=
  isLB_cons hL isEmptyElim
theorem interNumRed_one_eq (hL : L.IsLB) (Z : Closeds X) :
    letI := algebraΓAlong k (redι Z)
    interNumRed k Z ![L] = interNum k (structureModule _) ![L.pull (redι Z)] := by
  letI := algebraΓAlong k (redι Z)
  refine (interNumOn_eq_interNum_pull (appTop_algebraMap_along k (redι Z))
    (isLB_vecOne hL)).trans (congrArg _ (funext fun i => ?_))
  fin_cases i
  rfl
theorem IsCompleteCurve.isProper_strHom (hZ : IsCompleteCurve k Z) :
    letI := algebraΓAlong k (redι Z)
    IsProper (strHom k (Scheme.IdealSheafData.vanishingIdeal Z).subscheme) := by
  letI := algebraΓAlong k (redι Z)
  rw [← comp_strHom (appTop_algebraMap_along k (redι Z))]
  exact hZ.3
theorem IsCompleteCurve.interNumRed_of_cls_eq_add (hZ : IsCompleteCurve k Z) (hH : IsAmpleLB H)
    (hN : N.IsLB) (hA : A.IsLB) (hB : B.IsLB) (e : cls N hN = cls A hA + cls B hB) :
    interNumRed k Z ![N] = interNumRed k Z ![A] + interNumRed k Z ![B] := by
  letI := algebraΓAlong k (redι Z)
  have := hZ.isProper_strHom
  rw [interNumRed_one_eq hN, interNumRed_one_eq hA, interNumRed_one_eq hB]
  exact interNum_one_of_cls_eq_add (hH.pull_of_isClosedImmersion (redι Z))
    ((topologicalKrullDim_red Z).trans hZ.2) (LB.isLB_pull hN _) (LB.isLB_pull hA _)
    (LB.isLB_pull hB _) (by rw [cls_pull hN, cls_pull hA, cls_pull hB, e, map_add])
theorem interNumRed_one_eq_zero (hL : L.IsLB) (e : cls L hL = 0) (Z : Closeds X) :
    interNumRed k Z ![L] = 0 :=
  interNum_eq_zero_of_cls_eq_zero k _ (isLB_vecOne hL) 0 e
theorem IsCompleteCurve.interNumRed_lbPow (hZ : IsCompleteCurve k Z) (hH : IsAmpleLB H)
    (hL : L.IsLB) (n : ℕ) : interNumRed k Z ![lbPow L n] = n * interNumRed k Z ![L] := by
  induction n with
  | zero => rw [interNumRed_one_eq_zero (isLB_lbPow hL 0) (by rw [cls_lbPow hL, zero_nsmul])]; simp
  | succ n ih =>
    rw [hZ.interNumRed_of_cls_eq_add hH (isLB_lbPow hL (n + 1)) (isLB_lbPow hL n) hL
      (by rw [cls_lbPow hL, cls_lbPow hL, succ_nsmul]), ih]
    push_cast
    ring
theorem IsCompleteCurve.interNumRed_dual (hZ : IsCompleteCurve k Z) (hH : IsAmpleLB H)
    (hL : L.IsLB) : interNumRed k Z ![dual L] = -interNumRed k Z ![L] := by
  have := hZ.interNumRed_of_cls_eq_add hH (LB.isLB_triv X) (isLB_dual hL) hL
    (cls_dual_add hL).symm
  rw [interNumRed_one_eq_zero (LB.isLB_triv X) rfl] at this
  omega
theorem IsCompleteCurve.interNumRed_nonneg_of_sec (hZ : IsCompleteCurve k Z) (hH : IsAmpleLB H)
    (hL : L.IsLB) (s : L.Sec) {x : X} (hx : x ∈ Z) (hs : x ∈ nonzeroLocus s) :
    0 ≤ interNumRed k Z ![L] ∧ ((∃ y ∈ Z, y ∉ nonzeroLocus s) → 0 < interNumRed k Z ![L]) := by
  letI := algebraΓAlong k (redι Z)
  have := hZ.isProper_strHom
  have := isIntegral_red hZ.1
  obtain ⟨x, rfl⟩ := (range_redι Z).ge hx
  have e := nonzeroLocus_secPull s (redι Z)
  have h := interNum_one_nonneg_of_sec (k := k) (hH.pull_of_isClosedImmersion (redι Z))
    ((topologicalKrullDim_red Z).trans hZ.2) (LB.isLB_pull hL _) (secPull s (redι Z))
    ((sec_ne_zero_iff _).1 (sec_ne_zero_of_mem (e.ge hs)))
  rw [interNumRed_one_eq hL]
  refine ⟨h.1, fun ⟨y, hy, hy'⟩ => h.2 fun ht => ?_⟩
  obtain ⟨y, rfl⟩ := (range_redι Z).ge hy
  exact hy' (e.le (ht.ge trivial))
theorem IsCompleteCurve.exists_open (hZ : IsCompleteCurve k Z) :
    ∃ x ∈ Z, ∃ y ∈ Z, ∃ U : X.Opens, x ∈ U ∧ y ∉ U := by
  by_contra! h
  have hs : (Z : Set X).Subsingleton := fun x hx y hy =>
    ((inseparable_iff_forall_isOpen).2 fun U hU =>
      ⟨h x hx y hy ⟨U, hU⟩, h y hy x hx ⟨U, hU⟩⟩).eq
  have := hs.coe_sort
  have h0 := topologicalKrullDim_zero_of_discreteTopology (Z : Set X)
  rw [hZ.2] at h0
  exact absurd h0 (by decide)
theorem IsAmpleLB.interNumRed_pos (hA : IsAmpleLB A) (hZ : IsCompleteCurve k Z) :
    0 < interNumRed k Z ![A] := by
  obtain ⟨x, hx, y, hy, U, hxU, hyU⟩ := hZ.exists_open
  obtain ⟨n, hn, s, hs, hle, -⟩ := hA.exists_affine_le hxU
  have h := (hZ.interNumRed_nonneg_of_sec hA (isLB_lbPow hA.isLB n) s hx hs).2
    ⟨y, hy, fun h => hyU (hle h)⟩
  rw [hZ.interNumRed_lbPow hA hA.isLB] at h
  exact (pos_iff_pos_of_mul_pos h).1 (Nat.cast_pos.2 hn)
end Degree
section Nef
variable {k : Type} [Field k] {X Y : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L M N A B : LB X}
theorem IsGenerated.isNef (h : IsGenerated L) (hH : IsAmpleLB H) : IsNef k L :=
  ⟨h.isLB, fun _ hZ =>
    have ⟨x, hx⟩ := hZ.1.nonempty
    have ⟨s, hs⟩ := h.exists_mem x
    (hZ.interNumRed_nonneg_of_sec hH h.isLB s hx hs).1⟩
theorem IsAmpleLB.isNef (h : IsAmpleLB A) : IsNef k A :=
  ⟨h.isLB, fun _ hZ => (h.interNumRed_pos hZ).le⟩
theorem IsNef.of_cls_eq_add (hA : IsNef k A) (hB : IsNef k B) (hH : IsAmpleLB H) (hN : N.IsLB)
    (e : cls N hN = cls A hA.isLB + cls B hB.isLB) : IsNef k N :=
  ⟨hN, fun Z hZ => (add_nonneg (hA.2 Z hZ) (hB.2 Z hZ)).trans_eq
    (hZ.interNumRed_of_cls_eq_add hH hN hA.isLB hB.isLB e).symm⟩
theorem IsNef.tens (hA : IsNef k A) (hB : IsNef k B) (hH : IsAmpleLB H) : IsNef k (tens A B) :=
  hA.of_cls_eq_add hB hH (isLB_tens hA.isLB hB.isLB) rfl
theorem IsNef.pow (h : IsNef k L) (hH : IsAmpleLB H) (n : ℕ) : IsNef k (lbPow L n) :=
  ⟨isLB_lbPow h.isLB n, fun Z hZ => (mul_nonneg (Nat.cast_nonneg n) (h.2 Z hZ)).trans_eq
    (hZ.interNumRed_lbPow hH h.isLB n).symm⟩
end Nef
section PsEff
variable {X : Scheme.{0}} {H L M N A B : LB X}
theorem cls_lbPow_tens_lbPow (hN : N.IsLB) (hA : A.IsLB) (m r : ℕ)
    (h : (lbPow (tens (lbPow N m) A) r).IsLB) :
    cls _ h = r • (m • cls N hN + cls A hA) := by
  rw [cls_lbPow (isLB_tens (isLB_lbPow hN m) hA), cls_tens (isLB_lbPow hN m) hA, cls_lbPow hN]
variable [IsIntegral X]
theorem isPsEff_of_hasNonzeroSec_pow (hH : IsAmpleLB H) (hL : L.IsLB) {n : ℕ} (hn : 1 ≤ n)
    (h : HasNonzeroSec (lbPow L n)) : IsPsEff L := by
  obtain ⟨q, hq, hg⟩ := hH.exists_isGenerated_pow
  refine ⟨hL, H, hH, fun m _ => ⟨n * q, Nat.mul_pos hn hq,
    (h.pow (isLB_lbPow hL n) (m * q)).of_cls_eq_add (hg.hasNonzeroSec.pow hg.isLB n)
      (isLB_lbPow (isLB_tens (isLB_lbPow hL m) hH.isLB) _) (isLB_lbPow (isLB_lbPow hL n) _)
      (isLB_lbPow hg.isLB n) ?_⟩⟩
  rw [cls_lbPow_tens_lbPow hL hH.isLB, cls_lbPow (isLB_lbPow hL n), cls_lbPow hL,
    cls_lbPow hg.isLB, cls_lbPow hH.isLB]
  module
theorem HasNonzeroSec.isPsEff (h : HasNonzeroSec L) (hL : L.IsLB) (hH : IsAmpleLB H) :
    IsPsEff L :=
  isPsEff_of_hasNonzeroSec_pow hH hL le_rfl (h.pow hL 1)
theorem EffCartierData.isPsEff (D : EffCartierData X) (hH : IsAmpleLB H) : IsPsEff D.lb :=
  D.hasNonzeroSec.isPsEff D.isLB_lb hH
theorem IsGenerated.isPsEff (h : IsGenerated L) (hH : IsAmpleLB H) : IsPsEff L :=
  h.hasNonzeroSec.isPsEff h.isLB hH
theorem IsAmpleLB.isPsEff (h : IsAmpleLB A) : IsPsEff A :=
  have ⟨_, hn, hg⟩ := h.exists_isGenerated_pow
  isPsEff_of_hasNonzeroSec_pow h h.isLB hn hg.hasNonzeroSec
theorem IsPsEff.of_cls_eq_add (hL : IsPsEff L) (hM : IsPsEff M) (hN : N.IsLB)
    (e : cls N hN = cls L hL.isLB + cls M hM.isLB) : IsPsEff N := by
  obtain ⟨A, hA, hs⟩ := hL.2
  obtain ⟨B, hB, ht⟩ := hM.2
  have hAB := isLB_tens hA.isLB hB.isLB
  have hD := Semi.LB.isLB_div hAB hA.isLB
  refine ⟨hN, tens A B, hA.tensor hB hAB ((cls_eq_zero_iff (Semi.LB.isLB_div hD hB.isLB)).1 ?_),
    fun m hm => ?_⟩
  · rw [cls_div hD hB.isLB, cls_div hAB hA.isLB, cls_tens hA.isLB hB.isLB]
    abel
  obtain ⟨r, hr, hr'⟩ := hs m hm
  obtain ⟨q, hq, hq'⟩ := ht m hm
  have h₁ := isLB_lbPow (isLB_tens (isLB_lbPow hL.1 m) hA.isLB) r
  have h₂ := isLB_lbPow (isLB_tens (isLB_lbPow hM.1 m) hB.isLB) q
  refine ⟨r * q, Nat.mul_pos hr hq, (hr'.pow h₁ q).of_cls_eq_add (hq'.pow h₂ r)
    (isLB_lbPow (isLB_tens (isLB_lbPow hN m) hAB) _) (isLB_lbPow h₁ q) (isLB_lbPow h₂ r) ?_⟩
  rw [cls_lbPow_tens_lbPow hN hAB, cls_lbPow h₁, cls_lbPow h₂, cls_lbPow_tens_lbPow hL.1 hA.isLB,
    cls_lbPow_tens_lbPow hM.1 hB.isLB, cls_tens hA.isLB hB.isLB, e]
  module
theorem IsPsEff.tens (hL : IsPsEff L) (hM : IsPsEff M) : IsPsEff (tens L M) :=
  hL.of_cls_eq_add hM (isLB_tens hL.isLB hM.isLB) rfl
end PsEff
section Big
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L M N A B : LB X}
theorem finite_coh_zero_twist_of_isProjOver {f : X ⟶ Sp k}
    (hf : ∀ r, algebraMap k Γ(X, ⊤) r = f.appTop ((Scheme.ΓSpecIso (.of k)).inv r))
    (h : IsProjOver f) (hL : L.IsLB) : Module.Finite k (coh (twist (structureModule X) L) 0) :=
  finite_coh_twist_of_isProjOver hf _ h hL 0
theorem lineBundleHasNonzeroSection_of_globalSectionsDim_pos (h : 0 < lbH0 k L) : HasNonzeroSec L :=
  hasNonzeroSec_iff_nontrivial.2 (Module.nontrivial_of_finrank_pos h)
theorem lineBundleGlobalSectionsDim_le_of_picardClass_add [IsIntegral X] [IsLocallyNoetherian X] (hN : N.IsLB) (hA : A.IsLB)
    (hB : B.IsLB) (e : cls N hN = cls A hA + cls B hB) (h : HasNonzeroSec B)
    (hfin : Module.Finite k (coh (twist (structureModule X) N) 0)) : lbH0 k A ≤ lbH0 k N := by
  obtain ⟨s, hs⟩ := hasNonzeroSec_iff.1 h
  obtain ⟨i⟩ := nonempty_twist_twist_iso_of_cls_eq (structureModule X) hA hB hN e
  have := Twist.isQuasicoherent_twist (F := structureModule X) hA
  have : Mono (Twist.secHom (twist (structureModule X) A) s) := by
    rw [mono_secHom_iff _ hB, Twist.assPoints_twist hA, ← mono_cutHom_iff _ hB]
    exact (mono_cutHom_structureModule_iff hB s).2 hs
  exact LinearMap.finrank_le_finrank_of_injective
    (cohOn.map_zero_injective_of_mono k ⊤ (Twist.secHom (twist (structureModule X) A) s ≫ i.hom))
theorem isBig_iff {f : X ⟶ Sp k}
    (hf : ∀ r, algebraMap k Γ(X, ⊤) r = f.appTop ((Scheme.ΓSpecIso (.of k)).inv r))
    (h : IsProjOver f) {D : ℕ} (hD : topologicalKrullDim X = D) :
    IsBig k L ↔ L.IsLB ∧ ∃ c : ℝ, 0 < c ∧
      ∃ᶠ m : ℕ in atTop, c * (m : ℝ) ^ D ≤ lbH0 k (lbPow L m) := by
  refine ⟨fun hL => ⟨hL.1, ?_⟩, fun hL => ⟨hL.1,
    fun m => finite_coh_zero_twist_of_isProjOver hf h (isLB_lbPow hL.1 m), D, hD, hL.2⟩⟩
  obtain ⟨D', hD', hc⟩ := hL.3
  obtain rfl : D' = D := by exact_mod_cast hD'.symm.trans hD
  exact hc
theorem hasNonzeroSection_of_le_sectionBound {c : ℝ} (hc : 0 < c) {m D : ℕ} (hm : 1 ≤ m)
    (h : c * (m : ℝ) ^ D ≤ lbH0 k L) : HasNonzeroSec L :=
  lineBundleHasNonzeroSection_of_globalSectionsDim_pos (k := k) (Nat.cast_pos.1
    ((mul_pos hc (pow_pos (Nat.cast_pos.2 hm) D)).trans_le h))
theorem IsBig.frequently_hasNonzeroSec (h : IsBig k L) :
    ∃ᶠ m : ℕ in atTop, HasNonzeroSec (lbPow L m) :=
  have ⟨_, _, _, hc, hm⟩ := h.3
  (hm.and_eventually (eventually_ge_atTop 1)).mono fun _ hm =>
    hasNonzeroSection_of_le_sectionBound hc hm.2 hm.1
theorem IsBig.isPsEff [IsIntegral X] (h : IsBig k L) (hH : IsAmpleLB H) : IsPsEff L :=
  have ⟨_, hm, hm'⟩ := (h.frequently_hasNonzeroSec.and_eventually (eventually_ge_atTop 1)).exists
  isPsEff_of_hasNonzeroSec_pow hH h.1 hm' hm
section Proj
variable [IsIntegral X] {f : X ⟶ Sp k}
  (hf : ∀ r, algebraMap k Γ(X, ⊤) r = f.appTop ((Scheme.ΓSpecIso (.of k)).inv r))
  (hp : IsProjOver f)
include hf hp
theorem IsBig.pow (h : IsBig k L) {n : ℕ} (hn : 1 ≤ n) : IsBig k (lbPow L n) := by
  have := isNoetherian_of_isProjOver hp
  have hn' := isLB_lbPow h.1 n
  have hfin := fun m => finite_coh_zero_twist_of_isProjOver hf hp (isLB_lbPow hn' m)
  obtain ⟨D, hD, c, hc, hm⟩ := h.3
  refine ⟨hn', hfin, D, hD, c, hc, (hm.and_eventually (eventually_ge_atTop 1)).mono fun m hm =>
    hm.1.trans (Nat.cast_le.2 (lineBundleGlobalSectionsDim_le_of_picardClass_add (isLB_lbPow hn' m) (isLB_lbPow h.1 m)
      (isLB_lbPow (isLB_lbPow h.1 m) (n - 1)) ?_
      ((hasNonzeroSection_of_le_sectionBound hc hm.2 hm.1).pow (isLB_lbPow h.1 m) _) (hfin m)))⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cls_lbPow hn', cls_lbPow (isLB_lbPow h.1 m), cls_lbPow h.1, cls_lbPow h.1,
    Nat.add_sub_cancel]
  module
end Proj
end Big
namespace ProjSpace
variable (k : Type) [Field k] (N : ℕ)
theorem topologicalKrullDim_eq : topologicalKrullDim (PSpace k N) = N := by
  have hc : ∀ i, topologicalKrullDim (chart k N i : Set (PSpace k N)) = N := fun i => by
    rw [topologicalKrullDim_eq_of_isEmbedding (chartι k N i).isOpenEmbedding.isEmbedding
      (congrArg SetLike.coe (opensRange_chartι k N i))]
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim
      (R := MvPolynomial {j // j ≠ i} k)).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  refine le_antisymm (topologicalKrullDim_le_of_forall_exists_isOpen fun x => ?_)
    ((hc 0).ge.trans (topologicalKrullDim_subspace_le _ _))
  obtain ⟨i, hi⟩ := exists_mem_chart k N x
  exact ⟨_, (chart k N i).isOpen, hi, (hc i).le⟩
theorem algebraMap_top_eq (r : k) : algebraMap k Γ(PSpace k N, ⊤) r =
    (PSpace.str k N).appTop ((Scheme.ΓSpecIso (.of k)).inv r) := by
  rw [algebraMap_sections_eq, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl
theorem isProjOver_str : IsProjOver (PSpace.str k N) :=
  have := isProper_str k N
  (isAmple_projective_O_one k N).isProjOver _
theorem sectionDim_twistingSheaf_pow (m : ℕ) : lbH0 k (lbPow (O1 k N) m) = (m + N).choose N := by
  have h := (chi_eq_hdim_zero k fun _ hp => ProjCoh.subsingleton_coh_of_neg_le k N (n := m)
    (by omega) hp).symm.trans (ProjCoh.chi_sheafO k N m)
  rw [← Nat.cast_add, Ring.choose_natCast] at h
  exact Nat.cast_injective h
theorem isNef_twistingSheaf : IsNef k (O1 k N) := (isAmple_projective_O_one k N).isNef
theorem isBig_twistingSheaf : IsBig k (O1 k N) := by
  refine (isBig_iff (algebraMap_top_eq k N) (isProjOver_str k N) (topologicalKrullDim_eq k N)).2
    ⟨O1_isLB k N, (N.factorial : ℝ)⁻¹, by positivity, Frequently.of_forall fun m => ?_⟩
  rw [sectionDim_twistingSheaf_pow, ← div_eq_inv_mul]
  refine le_trans ?_ (Nat.pow_le_choose N (m + N))
  gcongr
  omega
theorem isCompleteCurve_top : IsCompleteCurve k (⊤ : Closeds (PSpace k 1)) :=
  have := isProper_str k 1
  (isCompleteCurve_iff (algebraMap_top_eq k 1)).2 ⟨IrreducibleSpace.isIrreducible_univ _,
    (topologicalKrullDim_eq_of_isEmbedding Topology.IsEmbedding.id Set.range_id).trans
      (topologicalKrullDim_eq k 1)⟩
example : lbH0 ℚ (lbPow (O1 ℚ 2) 2) = 6 := sectionDim_twistingSheaf_pow ℚ 2 2
example : 0 < interNumRed k (⊤ : Closeds (PSpace k 1)) ![O1 k 1] ∧
    interNumRed k (⊤ : Closeds (PSpace k 1)) ![dual (O1 k 1)] < 0 := by
  have h := (isAmple_projective_O_one k 1).interNumRed_pos (isCompleteCurve_top k)
  rw [(isCompleteCurve_top k).interNumRed_dual (isAmple_projective_O_one k 1) (O1_isLB k 1)]
  omega
example : IsNef k (lbPow (O1 k 2) 3) ∧ IsBig k (lbPow (O1 k 2) 3) ∧ IsPsEff (lbPow (O1 k 2) 3) :=
  have h := (isBig_twistingSheaf k 2).pow (algebraMap_top_eq k 2) (isProjOver_str k 2) (n := 3) (by norm_num)
  ⟨(isNef_twistingSheaf k 2).pow (isAmple_projective_O_one k 2) 3, h, h.isPsEff (isAmple_projective_O_one k 2)⟩
end ProjSpace
end GlobalTheory



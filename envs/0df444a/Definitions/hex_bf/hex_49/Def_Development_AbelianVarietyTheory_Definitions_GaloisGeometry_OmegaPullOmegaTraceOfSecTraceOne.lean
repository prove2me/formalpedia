-- Prove2me | Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T13:47:23.377685+00:00
-- url     : https://prove2.me/theorems/bf49a9a3-d27f-5740-bd5c-077d96a4112b
-- title:
--   Omega Pull Omega Trace Of Sec Trace One
-- statement:
--   Definitions and structural lemmas for Omega Pull Omega Trace Of Sec Trace One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OmegaPullOmegaTraceOfSecTraceOne.lean

import Mathlib
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_29.hex_48.Thm_GlobalTheory_FiniteAmple_isPushout_app
import Theorems.hex_8a.hex_49.Thm_GlobalTheory_HodgeCoh_algTrace_algebraMap_of_bijective
import Theorems.hex_97.hex_b8.Thm_GlobalTheory_HodgeCoh_algTrace_eq_trace
import Theorems.hex_42.hex_bc.Thm_GlobalTheory_HodgeCoh_algTrace_of_isPushout
import Theorems.hex_ed.hex_38.Thm_GlobalTheory_HodgeCoh_formPull_id
import Theorems.hex_2f.hex_83.Thm_GlobalTheory_HodgeCoh_formTrace_smul_formLin
import Theorems.hex_5f.hex_b1.Thm_GlobalTheory_HodgeCoh_hodgePull_id
import Theorems.hex_ab.hex_20.Thm_GlobalTheory_HodgeCoh_homOfAffine_app
import Theorems.hex_c4.hex_7e.Thm_GlobalTheory_HodgeCoh_hom_ext_affine
import Theorems.hex_cd.hex_2a.Thm_GlobalTheory_HodgeCoh_omegaPull_id
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_94.hex_57.Thm_GlobalTheory_cohOn_pull_map
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
section Sec
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} (s : X ⟶ Sp k) (s' : X' ⟶ Sp k) (f : X' ⟶ X)
abbrev secAlg (U : X.Opens) : Algebra (Sec s U) (Sec s' (f ⁻¹ᵁ U)) := (appSec s s' f U).toAlgebra
variable {s s' f}
theorem sec_isScalarTower (hf : f ≫ s = s') (U : X.Opens) :
    letI := secAlg s s' f U
    IsScalarTower k (Sec s U) (Sec s' (f ⁻¹ᵁ U)) :=
  letI := secAlg s s' f U
  .of_algebraMap_eq fun r ↦ ((semiHom_appSec hf U).map_algebraMap r).symm
theorem sec_finite [IsFinite f] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := secAlg s s' f U
    Module.Finite (Sec s U) (Sec s' (f ⁻¹ᵁ U)) :=
  f.finite_app U hU
theorem sec_etale [IsFinite f] [Etale f] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := secAlg s s' f U
    Algebra.Etale (Sec s U) (Sec s' (f ⁻¹ᵁ U)) := by
  have h := HasRingHomProperty.appLE @Etale f inferInstance ⟨U, hU⟩ ⟨f ⁻¹ᵁ U, hU.preimage f⟩ le_rfl
  rw [← Scheme.Hom.app_eq_appLE] at h
  exact h
variable [IsFinite f] [Etale f]
variable (s s') in

def secTrace {U : X.Opens} (hU : IsAffineOpen U) : Sec s' (f ⁻¹ᵁ U) →+ Sec s U :=
  letI := secAlg s s' f U
  haveI := sec_finite (s := s) (s' := s') (f := f) hU
  haveI := sec_etale (s := s) (s' := s') (f := f) hU
  (etTrace (Sec s U) (Sec s' (f ⁻¹ᵁ U))).toAddMonoidHom
theorem secTrace_res {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (b' : Sec s' (f ⁻¹ᵁ U)) :
    Sec.res s h (secTrace s s' hU b') = secTrace s s' hV (Sec.res s' (f.preimage_mono h) b') := by
  letI : Algebra (Sec s U) (Sec s V) := (Sec.res s h : Sec s U →+* Sec s V).toAlgebra
  letI : Algebra (Sec s' (f ⁻¹ᵁ U)) (Sec s' (f ⁻¹ᵁ V)) :=
    (Sec.res s' (f.preimage_mono h) : Sec s' (f ⁻¹ᵁ U) →+* Sec s' (f ⁻¹ᵁ V)).toAlgebra
  letI := secAlg s s' f U
  letI := secAlg s s' f V
  letI : Algebra (Sec s U) (Sec s' (f ⁻¹ᵁ V)) :=
    ((appSec s s' f V).comp (Sec.res s h : Sec s U →+* Sec s V)).toAlgebra
  haveI : IsScalarTower (Sec s U) (Sec s V) (Sec s' (f ⁻¹ᵁ V)) := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower (Sec s U) (Sec s' (f ⁻¹ᵁ U)) (Sec s' (f ⁻¹ᵁ V)) :=
    .of_algebraMap_eq fun b ↦ ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) b
  haveI : Algebra.IsPushout (Sec s U) (Sec s' (f ⁻¹ᵁ U)) (Sec s V) (Sec s' (f ⁻¹ᵁ V)) :=
    CommRingCat.isPushout_iff_isPushout.1 (GlobalTheory.FiniteAmple.isPushout_app f hU hV h)
  haveI := this.symm
  haveI := sec_finite (s := s) (s' := s') (f := f) hU
  haveI := sec_etale (s := s) (s' := s') (f := f) hU
  haveI := sec_finite (s := s) (s' := s') (f := f) hV
  haveI := sec_etale (s := s) (s' := s') (f := f) hV
  haveI := projective_of_etale (Sec s U) (Sec s' (f ⁻¹ᵁ U))
  haveI := projective_of_etale (Sec s V) (Sec s' (f ⁻¹ᵁ V))
  change Sec.res s h (algTrace (Sec s U) (Sec s' (f ⁻¹ᵁ U)) b') =
    algTrace (Sec s V) (Sec s' (f ⁻¹ᵁ V)) (algebraMap (Sec s' (f ⁻¹ᵁ U)) (Sec s' (f ⁻¹ᵁ V)) b')
  exact (algTrace_of_isPushout (C := Sec s V) (C' := Sec s' (f ⁻¹ᵁ V)) b').symm
end Sec
section Forms
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k}
  {f : X' ⟶ X} [IsFinite f] [Etale f]
def formTraceU (hf : f ≫ s = s') {U : X.Opens} (hU : IsAffineOpen U) (j : ℕ) :
    OmU s' (f ⁻¹ᵁ U) j →+ OmU s U j :=
  letI := secAlg s s' f U
  haveI := sec_isScalarTower hf U
  haveI := sec_finite (s := s) (s' := s') (f := f) hU
  haveI := sec_etale (s := s) (s' := s') (f := f) hU
  (formTrace k (Sec s U) (Sec s' (f ⁻¹ᵁ U)) j).toAddMonoidHom
theorem formTraceU_smul_formPull (hf : f ≫ s = s') {U : X.Opens} (hU : IsAffineOpen U) {j : ℕ}
    (b' : Sec s' (f ⁻¹ᵁ U)) (x : OmU s U j) :
    formTraceU hf hU j (b' • formPull hf U j x) = secTrace s s' hU b' • x := by
  letI := secAlg s s' f U
  haveI := sec_isScalarTower hf U
  haveI := sec_finite (s := s) (s' := s') (f := f) hU
  haveI := sec_etale (s := s) (s' := s') (f := f) hU
  exact formTrace_smul_formLin k (Sec s U) (Sec s' (f ⁻¹ᵁ U)) b' x
theorem formTraceU_smul (hf : f ≫ s = s') {U : X.Opens} (hU : IsAffineOpen U) {j : ℕ}
    (b : Sec s U) (y : OmU s' (f ⁻¹ᵁ U) j) :
    formTraceU hf hU j (appSec s s' f U b • y) = b • formTraceU hf hU j y := by
  letI := secAlg s s' f U
  haveI := sec_isScalarTower hf U
  haveI := sec_finite (s := s) (s' := s') (f := f) hU
  haveI := sec_etale (s := s) (s' := s') (f := f) hU
  have e : appSec s s' f U b • y = b • y := algebraMap_smul (Sec s' (f ⁻¹ᵁ U)) b y
  rw [e]
  change formTrace k (Sec s U) (Sec s' (f ⁻¹ᵁ U)) j (b • y) = b • formTrace k _ _ j y
  exact (formTrace k (Sec s U) (Sec s' (f ⁻¹ᵁ U)) j).map_smul b y
theorem formOm_induction (hf : f ≫ s = s') {U : X.Opens} (hU : IsAffineOpen U) {j : ℕ}
    {P : OmU s' (f ⁻¹ᵁ U) j → Prop} (h0 : P 0) (ha : ∀ y z, P y → P z → P (y + z))
    (hm : ∀ (b' : Sec s' (f ⁻¹ᵁ U)) (x : OmU s U j), P (b' • formPull hf U j x))
    (y : OmU s' (f ⁻¹ᵁ U) j) : P y := by
  letI := secAlg s s' f U
  haveI := sec_isScalarTower hf U
  haveI := sec_etale (s := s) (s' := s') (f := f) hU
  have hb := isBaseChange_formLin k (Sec s U) (Sec s' (f ⁻¹ᵁ U)) j
  obtain ⟨z, rfl⟩ := hb.equiv.surjective y
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact h0
  | add a b ha' hb' => rw [map_add]; exact ha _ _ ha' hb'
  | tmul b' x => rw [hb.equiv_tmul]; exact hm b' x
theorem formTraceU_res (hf : f ≫ s = s') {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) {j : ℕ} (y : OmU s' (f ⁻¹ᵁ U) j) :
    formRes s h j (formTraceU hf hU j y) =
      formTraceU hf hV j (formRes s' (f.preimage_mono h) j y) := by
  refine formOm_induction (P := fun y ↦ formRes s h j (formTraceU hf hU j y) =
      formTraceU hf hV j (formRes s' (f.preimage_mono h) j y)) hf hU ?_ (fun y z hy hz ↦ ?_)
    (fun b' x ↦ ?_) y
  · simp only [map_zero]
  · simp only [map_add, hy, hz]
  · rw [formTraceU_smul_formPull, formRes_smul, formRes_smul, formRes_formPull,
      formTraceU_smul_formPull, secTrace_res hU hV h]
end Forms
section Omega
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k}
  {f : X' ⟶ X} [IsFinite f] [Etale f]
def omegaTraceU (hf : f ≫ s = s') (j : ℕ) {U : X.Opens} (hU : IsAffineOpen U) :
    Γ((Scheme.Modules.pushforward f).obj (Omega s' j), U) →ₗ[Γ(X, U)] Γ(Omega s j, U) where
  toFun y := toOm s j U (formTraceU hf hU j ((toOmEquiv s' j (hU.preimage f)).symm y))
  map_add' y z := ((toOm s j U).toAddMonoidHom.comp ((formTraceU hf hU j).comp
    (toOmEquiv s' j (hU.preimage f)).symm.toLinearMap.toAddMonoidHom)).map_add y z
  map_smul' r y := by
    change toOm s j U (formTraceU hf hU j ((toOmEquiv s' j (hU.preimage f)).symm
      (appSec s s' f U (show Sec s U from r) • (show Γ(Omega s' j, f ⁻¹ᵁ U) from y)))) = _
    rw [LinearEquiv.map_smul, formTraceU_smul, LinearMap.map_smul]
    rfl
theorem omegaTraceU_toOm (hf : f ≫ s = s') (j : ℕ) {U : X.Opens} (hU : IsAffineOpen U)
    (y : OmU s' (f ⁻¹ᵁ U) j) :
    omegaTraceU hf j hU (toOm s' j (f ⁻¹ᵁ U) y) = toOm s j U (formTraceU hf hU j y) :=
  congrArg (fun z ↦ toOm s j U (formTraceU hf hU j z))
    ((toOmEquiv s' j (hU.preimage f)).symm_apply_apply y)
theorem omegaTraceU_res (hf : f ≫ s = s') (j : ℕ) {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U)
    (y : Γ((Scheme.Modules.pushforward f).obj (Omega s' j), U)) :
    (Omega s j).presheaf.map (homOfLE h).op (omegaTraceU hf j hU y) =
      omegaTraceU hf j hV (((Scheme.Modules.pushforward f).obj (Omega s' j)).presheaf.map
        (homOfLE h).op y) := by
  obtain ⟨z, rfl⟩ := toOm_surjective (s := s') (j := j) (hU.preimage f) y
  have e : ((Scheme.Modules.pushforward f).obj (Omega s' j)).presheaf.map (homOfLE h).op
      (toOm s' j (f ⁻¹ᵁ U) z) = toOm s' j (f ⁻¹ᵁ V) (formRes s' (f.preimage_mono h) j z) :=
    res_toOm s' j (f.preimage_mono h) z
  rw [e, omegaTraceU_toOm, omegaTraceU_toOm, res_toOm, formTraceU_res hf hU hV h]
def omegaTrace (hf : f ≫ s = s') (j : ℕ) :
    (Scheme.Modules.pushforward f).obj (Omega s' j) ⟶ Omega s j :=
  homOfAffine (fun U ↦ omegaTraceU hf j U.2) (fun U V h ↦ omegaTraceU_res hf j U.2 V.2 h)
theorem omegaTrace_app_toOm (hf : f ≫ s = s') (j : ℕ) {U : X.Opens} (hU : IsAffineOpen U)
    (y : OmU s' (f ⁻¹ᵁ U) j) :
    (omegaTrace hf j).app U (toOm s' j (f ⁻¹ᵁ U) y) = toOm s j U (formTraceU hf hU j y) :=
  (homOfAffine_app _ _ ⟨U, hU⟩ _).trans (omegaTraceU_toOm hf j hU y)
theorem omegaTrace_toOm_smul_formPull (hf : f ≫ s = s') (j : ℕ) {U : X.Opens}
    (hU : IsAffineOpen U) (b' : Sec s' (f ⁻¹ᵁ U)) (x : OmU s U j) :
    (omegaTrace hf j).app U (toOm s' j (f ⁻¹ᵁ U) (b' • formPull hf U j x)) =
      toOm s j U (secTrace s s' hU b' • x) := by
  rw [omegaTrace_app_toOm hf j hU, formTraceU_smul_formPull]
theorem omegaTrace_ext (hf : f ≫ s = s') (j : ℕ)
    (T : (Scheme.Modules.pushforward f).obj (Omega s' j) ⟶ Omega s j)
    (hT : ∀ (U : X.Opens) (hU : IsAffineOpen U) (b' : Sec s' (f ⁻¹ᵁ U)) (x : OmU s U j),
      T.app U (toOm s' j (f ⁻¹ᵁ U) (b' • formPull hf U j x)) =
        toOm s j U (secTrace s s' hU b' • x)) : T = omegaTrace hf j := by
  refine hom_ext_affine fun U hU y ↦ ?_
  obtain ⟨z, rfl⟩ := toOm_surjective (s := s') (j := j) (hU.preimage f) y
  refine formOm_induction (P := fun z ↦ T.app U (toOm s' j (f ⁻¹ᵁ U) z) =
      (omegaTrace hf j).app U (toOm s' j (f ⁻¹ᵁ U) z)) hf hU ?_ (fun y z hy hz ↦ ?_)
    (fun b' x ↦ ?_) z
  · erw [map_zero, map_zero, map_zero]
  · erw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hy hz
  · rw [hT U hU, omegaTrace_toOm_smul_formPull]
end Omega
section Hodge
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k}
  {f : X' ⟶ X} [IsFinite f] [Etale f]
def hodgeTrace (hf : f ≫ s = s') (j q : ℕ) : hodgeH s' j q →ₗ[k] hodgeH s j q :=
  letI := algΓ s; letI := algΓ s'
  cohOn.map k (omegaTrace hf j) ⊤ q ∘ₗ
    (coh.pushforwardEquiv k (appTop_algebraMap hf) (Omega s' j) q).symm.toLinearMap
theorem hodgeTrace_hodgePull (hf : f ≫ s = s') (j q : ℕ) (x : hodgeH s j q) :
    letI := algΓ s
    hodgeTrace hf j q (hodgePull hf j q x) = cohOn.map k (omegaPull hf j ≫ omegaTrace hf j) ⊤ q x := by
  letI := algΓ s; letI := algΓ s'
  have e : hodgePull hf j q x = coh.pushforwardEquiv k (appTop_algebraMap hf) (Omega s' j) q
      (cohOn.map k (omegaPull hf j) ⊤ q x) := by
    have e' := cohOn.pull_map (σ := RingHom.id k) (appTop_algebraMap hf)
      (𝟙 ((Scheme.Modules.pushforward f).obj (Omega s' j))) (omegaPull hf j) (le_refl (f ⁻¹ᵁ ⊤))
      (n := q) x
    rw [Category.comp_id] at e'
    exact e'.symm
  change cohOn.map k (omegaTrace hf j) ⊤ q
    ((coh.pushforwardEquiv k (appTop_algebraMap hf) (Omega s' j) q).symm (hodgePull hf j q x)) = _
  rw [e, LinearEquiv.symm_apply_apply, cohOn.map_comp]
  rfl
end Hodge
section Identity
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k}
  {f : X' ⟶ X} [IsFinite f] [Etale f]
theorem secTrace_appSec_of_bijective {U : X.Opens} (hU : IsAffineOpen U)
    (h : Function.Bijective (appSec s s' f U)) (b : Sec s U) :
    secTrace s s' hU (appSec s s' f U b) = b := by
  letI := secAlg s s' f U
  haveI := sec_finite (s := s) (s' := s') (f := f) hU
  haveI := sec_etale (s := s) (s' := s') (f := f) hU
  haveI := projective_of_etale (Sec s U) (Sec s' (f ⁻¹ᵁ U))
  exact algTrace_algebraMap_of_bijective h b
variable (s) in

theorem secTrace_id {U : X.Opens} (hU : IsAffineOpen U) (b : Sec s U) :
    secTrace (f := 𝟙 X) s s hU b = b := by
  have h : Function.Bijective (appSec s s (𝟙 X) U) :=
    ConcreteCategory.bijective_of_isIso (Scheme.Hom.app (𝟙 X) U)
  have e : appSec s s (𝟙 X) U b = b := by
    change (Scheme.Hom.app (𝟙 X) U).hom b = b
    rw [Scheme.Hom.id_app]; rfl
  conv_lhs => rw [← e]
  exact secTrace_appSec_of_bijective hU h b
variable (s) in

theorem omegaTrace_id (j : ℕ) :
    omegaTrace (f := 𝟙 X) (Category.id_comp s) j =
      (Scheme.Modules.pushforwardId X).hom.app (Omega s j) := by
  refine (omegaTrace_ext (Category.id_comp s) j _ fun U hU b' x ↦ ?_).symm
  change toOm s j U (b' • formPull (f := 𝟙 X) (Category.id_comp s) U j x) =
    toOm s j U (secTrace s s hU b' • x)
  congr 1
  erw [secTrace_id s hU, formPull_id]
  rfl
variable (s) in

theorem hodgeTrace_id (j q : ℕ) (x : hodgeH s j q) :
    hodgeTrace (f := 𝟙 X) (Category.id_comp s) j q x = x := by
  letI := algΓ s
  have e := hodgeTrace_hodgePull (f := 𝟙 X) (Category.id_comp s) j q x
  rw [hodgePull_id, omegaPull_id, omegaTrace_id, Iso.inv_hom_id_app] at e
  exact e.trans (LinearMap.congr_fun (cohOn.map_id k _ ⊤ q) x)
end Identity
section Degree
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k}
  {f : X' ⟶ X} [IsFinite f] [Etale f]
end Degree
example : algTrace ℚ (ℚ × ℚ) 1 = 2 := by
  rw [algTrace_eq_trace, ← map_one (algebraMap ℚ (ℚ × ℚ)), Algebra.trace_algebraMap]
  simp
example : algTrace ℚ (ℚ × ℚ) (1, 0) = 1 := by
  rw [algTrace_eq_trace, Algebra.trace_eq_matrix_trace (Module.Basis.finTwoProd ℚ)]
  simp [Matrix.trace_fin_two, Algebra.leftMulMatrix_eq_repr_mul]
example {k : Type} [CommRing k] {X X' : Scheme.{0}} (s : X ⟶ Sp k) (f : X' ⟶ X) [IsFinite f]
    [Etale f] (r : k) (x : hodgeH (f ≫ s) 1 1) :
    hodgeTrace (s := s) rfl 1 1 (r • x) = r • hodgeTrace (s := s) rfl 1 1 x :=
  map_smul _ r x
example : hodgeTrace (f := 𝟙 (Sp ℤ)) (Category.id_comp (𝟙 (Sp ℤ))) 0 0 ≠ 0 := by
  intro h
  letI : Nontrivial Γ(Sp ℤ, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  haveI : Nontrivial (hodgeH (𝟙 (Sp ℤ)) 0 0) := (hodgeZeroZeroEquiv (𝟙 (Sp ℤ))).toEquiv.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : hodgeH (𝟙 (Sp ℤ)) 0 0)
  have := hodgeTrace_id (𝟙 (Sp ℤ)) 0 0 x
  rw [h] at this
  exact hx (this.symm.trans rfl)
end GlobalTheory.HodgeCoh



-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.isometric_pull_fs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:02.073483+00:00
-- url     : https://prove2.me/submissions/9aabd85d-8e48-4b75-9d15-bddc0481c6da

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatios
import Definitions.hex_d9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullback
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
import Definitions.hex_cc.hex_f9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfB
import Theorems.hex_01.hex_16.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_isometric_of_genTriv
import Theorems.hex_32.hex_2a.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_exists_unit
import Theorems.hex_f7.hex_1f.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_mem_of_hasVal
import Theorems.hex_58.hex_1b.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_valR_sec
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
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
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_74.hex_ae.Thm_GlobalTheory_Weight_IsConj_linComb
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_98.hex_c4.Thm_GlobalTheory_Weight_IsSmooth_addFn
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_75.hex_1f.Thm_GlobalTheory_ZH_RatModel_IsHom_inducedModelMorphism_comp_structureMap
import Theorems.hex_58.hex_d8.Thm_GlobalTheory_ZH_RatModel_IsHom_map_mem_O
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_ZH_RatModel_IsHom_val_comp
import Theorems.hex_b1.hex_a9.Thm_GlobalTheory_ZH_RatModel_mem_nonzeroLocus_iff_div
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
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
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_8d.hex_ba.Thm_ReciprocityTheory_AnForm_R_val_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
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


section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ZH GlobalTheory.ZH.RatModel
namespace PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
private theorem div_mem_O_of_div_of_genTriv (N : RatModel o Ω) {m : ℕ} {H : LB N.Z} {e : H.ι → Ω}
    (he : N.GenTriv H e) {s : Fin m → H.Sec} {t : Fin m → Ω} (hv : ∀ k, N.HasVal e (s k) (t k))
    (hs : ⨆ k, nonzeroLocus (s k) = ⊤) {a : H.ι} {z : N.Z} (hz : z ∈ H.U a) {k : Fin m}
    (hk : N.Div t k z) : e a / t k ∈ N.O z ∧ t k / e a ∈ N.O z := by
  obtain ⟨k0, hk0, h0⟩ := exists_unit he hv hs a z hz
  obtain ⟨hk1, hk2⟩ := hk
  refine ⟨?_, mem_of_hasVal (hv k) hz⟩
  have hmul : e a / t k = e a / t k0 * (t k0 / t k) := by field_simp
  rw [hmul]
  exact mul_mem h0 (hk2 k0)
private theorem val_ne_zero_of_unit_mem_O (N : RatModel o Ω) (y : Sp ℂ ⟶ N.Z) {x : Ω}
    (hx : x ∈ N.O (y (IsLocalRing.closedPoint ℂ))) (hx' : x⁻¹ ∈ N.O (y (IsLocalRing.closedPoint ℂ)))
    (hx0 : x ≠ 0) : N.val y x ≠ 0 := by
  have hsp : ∀ w, y w ⤳ y (IsLocalRing.closedPoint ℂ) := by
    intro w
    have hw := Subsingleton.elim w (IsLocalRing.closedPoint ℂ)
    subst hw
    exact specializes_rfl
  intro h0
  have h := RatModel.val_mul hsp hx hx'
  rw [mul_inv_cancel₀ hx0, RatModel.val_one, h0, zero_mul] at h
  exact one_ne_zero h
end PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
theorem _root_.solution {Z M : RatModel o Ω} {π : M.Z ⟶ Z.Z} (hπ : Z.IsHom M (AlgHom.id o Ω) π) {m : ℕ}
    {t : Fin m → Ω} {H' : LB Z.Z} (hH' : H'.IsLB) {e' : H'.ι → Ω} (he' : Z.GenTriv H' e') {s' : Fin m → H'.Sec}
    (hv' : ∀ k, Z.HasVal e' (s' k) (t k)) (hs' : ⨆ k, nonzeroLocus (s' k) = ⊤)
    {H : LB M.Z} (hH : H.IsLB) {e : H.ι → Ω} (he : M.GenTriv H e) {s : Fin m → H.Sec}
    (hv : ∀ k, M.HasVal e (s k) (t k)) (hs : ⨆ k, nonzeroLocus (s k) = ⊤)
    (Mt Mt' : (o →+* ℂ) → Matrix (Fin m) (Fin m) ℂ) (hdet hc hdet' hc') (r : ℝ)
    (hM : ∀ σ, Mt' σ = ((Real.exp r : ℝ) : ℂ) • Mt σ) :
    ((HermLB.fs Z.s hH' s' hs' Mt' hdet' hc').pull π hπ.inducedModelMorphism_comp_structureMap).Isometric
      ((HermLB.fs M.s hH s hs Mt hdet hc).shift (fun _ => r) (fun _ => rfl)) := by
  have hloc' : ∀ (l : H'.ι), ∀ z ∈ H'.U l, ∃ i, t i ≠ 0 ∧ e' l / t i ∈ Z.O z :=
    fun l z hz => exists_unit he' hv' hs' l z hz
  have hunit : ∀ (a : H.ι) (b0 : H'.ι) (z : M.Z), z ∈ H.U a → π z ∈ H'.U b0 →
      e' b0 / e a ∈ M.O z ∧ e a / e' b0 ∈ M.O z := by
    intro a b0 z hza hzb
    have hzt : π z ∈ (⊤ : Z.Z.Opens) := trivial
    rw [← hs'] at hzt
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hzt
    have hkZ : Z.Div t k (π z) := (RatModel.mem_nonzeroLocus_iff_div hH' he' hv' hloc' k (π z)).1 hk
    have hkM : M.Div t k z := hπ.div hkZ
    obtain ⟨hZ1, hZ2⟩ := div_mem_O_of_div_of_genTriv Z he' hv' hs' hzb hkZ
    obtain ⟨hM1, hM2⟩ := div_mem_O_of_div_of_genTriv M he hv hs hza hkM
    have hZ1' : e' b0 / t k ∈ M.O z := hπ.map_mem_O hZ1
    have hZ2' : t k / e' b0 ∈ M.O z := hπ.map_mem_O hZ2
    have htk : t k ≠ 0 := hkM.1
    have hb0 := he'.ne b0
    have ha0 := he.ne a
    have h1 : e' b0 / e a = e' b0 / t k * (t k / e a) := by field_simp
    have h2 : e a / e' b0 = e a / t k * (t k / e' b0) := by field_simp
    refine ⟨?_, ?_⟩
    · rw [h1]; exact mul_mem hZ1' hM2
    · rw [h2]; exact mul_mem hM1 hZ2'
  refine isometric_of_genTriv M _ _ (fun k => e' (k PUnit.unit)) e (he'.pull hπ) he ?_ ?_ ?_
  · intro a b z hz
    exact (hunit a (b PUnit.unit) z hz.1 (Set.mem_iInter.1 hz.2 PUnit.unit)).1
  · intro a b z hz
    rw [inv_div]
    exact (hunit a (b PUnit.unit) z hz.1 (Set.mem_iInter.1 hz.2 PUnit.unit)).2
  · intro σ a b y hya hyb
    simp only [HermLB.shift, HermLB.pull, HermLB.fs, Weight.addFn, Weight.linComb, Weight.pull, Weight.fsBasis,
      Weight.fs, Weight.combVal, Finset.univ_unique, Finset.sum_singleton, Int.cast_one, one_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hya' : y ∈ ptsIn M.s σ (H.U a) := hya
    have hmemb : ∀ w, π (y.1 w) ∈ H'.U (b default) := fun w =>
      Set.mem_iInter.1 (hyb (show w ∈ (⊤ : (Sp ℂ).Opens) from trivial)) default
    generalize hy' : Points.PtsOver.map π hπ.inducedModelMorphism_comp_structureMap (spMap σ) y = y'
    have hy1 : y'.1 = y.1 ≫ π := by rw [← hy']; rfl
    have hy'b : y' ∈ ptsIn Z.s σ (H'.U (b default)) := by
      intro w _
      show y'.1 w ∈ H'.U (b default)
      rw [hy1, Scheme.Hom.comp_apply]
      exact hmemb w
    have hz0a : y.1 (IsLocalRing.closedPoint ℂ) ∈ H.U a :=
      hya' (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (Sp ℂ).Opens) from trivial)
    have hz0b : π (y.1 (IsLocalRing.closedPoint ℂ)) ∈ H'.U (b default) := hmemb _
    have hsp : ∀ w, y.1 w ⤳ y.1 (IsLocalRing.closedPoint ℂ) := by
      intro w
      have hw := Subsingleton.elim w (IsLocalRing.closedPoint ℂ)
      subst hw
      exact specializes_rfl
    have hV : ∀ j, (secVal M.s σ) (s j) a y = M.val y.1 (t j / e a) := fun j => valR_sec (hv j) hya'
    have hW : ∀ j, (secVal Z.s σ) (s' j) (b default) y' = M.val y.1 (t j / e' (b default)) := by
      intro j
      have h1 : (secVal Z.s σ) (s' j) (b default) y' = Z.val y'.1 (t j / e' (b default)) :=
        valR_sec (hv' j) hy'b
      rw [h1, hy1]
      exact hπ.val_comp y.1 (IsLocalRing.closedPoint ℂ) (mem_of_hasVal (hv' j) hz0b)
    have hcu := hunit a (b default) _ hz0a hz0b
    have hc0 : M.val y.1 (e' (b default) / e a) ≠ 0 := by
      apply val_ne_zero_of_unit_mem_O M y.1 hcu.1 (by rw [inv_div]; exact hcu.2)
      exact div_ne_zero (he'.ne _) (he.ne a)
    have hfac : ∀ j, M.val y.1 (t j / e a) =
        M.val y.1 (t j / e' (b default)) * M.val y.1 (e' (b default) / e a) := by
      intro j
      have hmem : t j / e' (b default) ∈ M.O (y.1 (IsLocalRing.closedPoint ℂ)) :=
        hπ.map_mem_O (mem_of_hasVal (hv' j) hz0b)
      rw [← RatModel.val_mul hsp hmem hcu.1]
      congr 1
      have := he'.ne (b default)
      field_simp
    have hWne : ∃ k, M.val y.1 (t k / e' (b default)) ≠ 0 := by
      have hzt : π (y.1 (IsLocalRing.closedPoint ℂ)) ∈ (⊤ : Z.Z.Opens) := trivial
      rw [← hs'] at hzt
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hzt
      have hkZ : Z.Div t k (π (y.1 (IsLocalRing.closedPoint ℂ))) :=
        (RatModel.mem_nonzeroLocus_iff_div hH' he' hv' hloc' k _).1 hk
      obtain ⟨hZ1, hZ2⟩ := div_mem_O_of_div_of_genTriv Z he' hv' hs' hz0b hkZ
      refine ⟨k, val_ne_zero_of_unit_mem_O M y.1 (hπ.map_mem_O hZ2) ?_ (div_ne_zero hkZ.1 (he'.ne _))⟩
      rw [inv_div]
      exact hπ.map_mem_O hZ1
    have hT : (∑ x, ‖∑ j, Mt σ j x * M.val y.1 (t j / e' (b default))‖ ^ 2) ≠ 0 := by
      intro h0
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h0
      apply hdet σ
      rw [← Matrix.exists_vecMul_eq_zero_iff]
      refine ⟨fun j => M.val y.1 (t j / e' (b default)), ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hWne
        intro h
        exact hk (congrFun h k)
      · funext x
        have hx := h0 x (Finset.mem_univ x)
        have hx' := (pow_eq_zero_iff (n := 2) (by norm_num)).1 hx
        rw [norm_eq_zero] at hx'
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
        rw [← hx']
        apply Finset.sum_congr rfl
        intro j _
        ring
    simp only [hV, hW, hfac, hM σ, Matrix.smul_apply, smul_eq_mul]
    have hL : ∀ x, ‖∑ j, Mt σ j x * (M.val y.1 (t j / e' (b default)) * M.val y.1 (e' (b default) / e a))‖ ^ 2
        = ‖∑ j, Mt σ j x * M.val y.1 (t j / e' (b default))‖ ^ 2 * ‖M.val y.1 (e' (b default) / e a)‖ ^ 2 := by
      intro x
      rw [← mul_pow, ← norm_mul, Finset.sum_mul]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hR : ∀ x, ‖∑ j, ((Real.exp r : ℝ) : ℂ) * Mt σ j x * M.val y.1 (t j / e' (b default))‖ ^ 2
        = Real.exp r ^ 2 * ‖∑ j, Mt σ j x * M.val y.1 (t j / e' (b default))‖ ^ 2 := by
      intro x
      rw [show Real.exp r ^ 2 = ‖((Real.exp r : ℝ) : ℂ)‖ ^ 2 by
        rw [Complex.norm_of_nonneg (Real.exp_pos r).le], ← mul_pow, ← norm_mul, Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [hL, hR, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [Real.log_mul hT (pow_ne_zero 2 (norm_ne_zero_iff.2 hc0)),
      Real.log_mul (pow_ne_zero 2 (Real.exp_pos r).ne') hT,
      show Real.log (Real.exp r ^ 2) = 2 * r by rw [Real.log_pow, Real.log_exp]; push_cast; ring]
    ring
end PositivityTheory.UnitarySelfGeneration.FrameHeightScaling

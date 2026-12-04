-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.isometric_of_genTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:37.607984+00:00
-- url     : https://prove2.me/submissions/c9ece675-f52d-4487-9518-924fcd974448

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatios
import Definitions.hex_d9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullback
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
import Definitions.hex_cc.hex_f9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfB
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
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
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
private theorem valF_pt_mul' (M : RatModel o Ω) {V : M.Z.Opens} (hV : (V : Set M.Z).Nonempty)
    (a b : Γ(M.Z, V)) : valF M.pt V (a * b) = valF M.pt V a * valF M.pt V b := by
  have hgen : genericPoint M.Z ∈ V :=
    ((genericPoint_spec M.Z).mem_open_set_iff V.isOpen).mpr (by simpa using hV)
  have htop : ⊤ ≤ M.pt ⁻¹ᵁ V := by
    intro w _
    have hw : M.pt w ∈ Set.range M.pt := ⟨w, rfl⟩
    rw [M.gen] at hw
    show M.pt w ∈ V
    rw [hw]
    exact hgen
  unfold valF
  rw [dif_pos htop, dif_pos htop, dif_pos htop]
  simp only [map_mul]
private theorem valF_pt_one' (M : RatModel o Ω) {V : M.Z.Opens} (hV : (V : Set M.Z).Nonempty) :
    valF M.pt V 1 = 1 := by
  have hgen : genericPoint M.Z ∈ V :=
    ((genericPoint_spec M.Z).mem_open_set_iff V.isOpen).mpr (by simpa using hV)
  have htop : ⊤ ≤ M.pt ⁻¹ᵁ V := by
    intro w _
    have hw : M.pt w ∈ Set.range M.pt := ⟨w, rfl⟩
    rw [M.gen] at hw
    show M.pt w ∈ V
    rw [hw]
    exact hgen
  unfold valF
  rw [dif_pos htop]
  simp only [map_one]
private theorem exists_unit_valF_pt_eq_of_mem_O (M : RatModel o Ω) {V : M.Z.Opens} (hV : (V : Set M.Z).Nonempty)
    {x : Ω} (hx0 : x ≠ 0) (h1 : ∀ z ∈ V, x ∈ M.O z) (h2 : ∀ z ∈ V, x⁻¹ ∈ M.O z) :
    ∃ u : (Γ(M.Z, V))ˣ, valF M.pt V ↑u = x := by
  obtain ⟨f, hf⟩ := (RatModel.mem_ringOn_iff_exists hV).1 (RatModel.mem_ringOn.2 h1)
  obtain ⟨g, hg⟩ := (RatModel.mem_ringOn_iff_exists hV).1 (RatModel.mem_ringOn.2 h2)
  have hfg : f * g = 1 := RatModel.valF_injective M hV (by
    rw [valF_pt_mul' M hV, valF_pt_one' M hV, hf, hg, mul_inv_cancel₀ hx0])
  exact ⟨⟨f, g, hfg, by rw [mul_comm]; exact hfg⟩, hf⟩
private theorem valF_pt_unit_inv (M : RatModel o Ω) {V : M.Z.Opens} (hV : (V : Set M.Z).Nonempty)
    (v : (Γ(M.Z, V))ˣ) : valF M.pt V ↑v⁻¹ = (valF M.pt V ↑v)⁻¹ := by
  have h := valF_pt_mul' M hV ↑v ↑v⁻¹
  rw [Units.mul_inv, valF_pt_one' M hV] at h
  exact eq_inv_of_mul_eq_one_right h.symm
private theorem valF_pt_res (M : RatModel o Ω) {U V : M.Z.Opens} (h : V ≤ U)
    (hV : (V : Set M.Z).Nonempty) (v : (Γ(M.Z, U))ˣ) :
    valF M.pt V ↑(Semi.res h v) = valF M.pt U ↑v :=
  RatModel.valF_resG M h hV _
private theorem res_eq_mul_of_valF_eq (M : RatModel o Ω) {A B C D W : M.Z.Opens}
    (hW : (W : Set M.Z).Nonempty) (hA : W ≤ A) (hB : W ≤ B) (hC : W ≤ C) (hD : W ≤ D)
    (x : (Γ(M.Z, A))ˣ) (g₁ : (Γ(M.Z, B))ˣ) (g₂ : (Γ(M.Z, C))ˣ) (y : (Γ(M.Z, D))ˣ)
    (h : valF M.pt A ↑x = valF M.pt B ↑g₁ * (valF M.pt C ↑g₂)⁻¹ * valF M.pt D ↑y) :
    Semi.res hA x = Semi.res hB g₁ * (Semi.res hC g₂)⁻¹ * Semi.res hD y := by
  apply Units.ext
  apply RatModel.valF_injective M hW
  rw [Units.val_mul, Units.val_mul, valF_pt_mul' M hW, valF_pt_mul' M hW,
    valF_pt_unit_inv M hW, valF_pt_res M hA hW, valF_pt_res M hB hW,
    valF_pt_res M hC hW, valF_pt_res M hD hW]
  exact h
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
theorem _root_.solution (M : RatModel o Ω) (L L' : HermLB M.s) (e : L.B.ι → Ω) (e' : L'.B.ι → Ω)
    (he : M.GenTriv L.B e) (he' : M.GenTriv L'.B e')
    (h1 : ∀ a b, ∀ z ∈ L'.B.U a ⊓ L.B.U b, e b / e' a ∈ M.O z)
    (h2 : ∀ a b, ∀ z ∈ L'.B.U a ⊓ L.B.U b, (e b / e' a)⁻¹ ∈ M.O z)
    (hφ : ∀ (σ : o →+* ℂ) a b (y : CxPts M.s σ), y ∈ ptsIn M.s σ (L'.B.U a) → y ∈ ptsIn M.s σ (L.B.U b) →
      (L'.φ σ).φ a y = (L.φ σ).φ b y + Real.log (‖M.val y.1 (e b / e' a)‖ ^ 2)) : L.Isometric L' := by
  classical
  have hex : ∀ a b, ∃ u : (Γ(M.Z, L'.B.U a ⊓ L.B.U b))ˣ,
      (((L'.B.U a ⊓ L.B.U b : M.Z.Opens)) : Set M.Z).Nonempty →
        valF M.pt (L'.B.U a ⊓ L.B.U b) (u : Γ(M.Z, L'.B.U a ⊓ L.B.U b)) = e b / e' a := by
    intro a b
    by_cases hne : (((L'.B.U a ⊓ L.B.U b : M.Z.Opens)) : Set M.Z).Nonempty
    · have hx0 : e b / e' a ≠ 0 := div_ne_zero (he.ne b) (he'.ne a)
      obtain ⟨u, hu⟩ := exists_unit_valF_pt_eq_of_mem_O M hne hx0 (h1 a b) (h2 a b)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => absurd h hne⟩
  choose u hu using hex
  refine ⟨⟨fun p => u p.1 p.2⟩, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩
    by_cases hW : (((L'.B.U a ⊓ L.B.U b) ⊓ (L'.B.U a' ⊓ L.B.U b') : M.Z.Opens) : Set M.Z).Nonempty
    · obtain ⟨z, hz⟩ := id hW
      have key : valF M.pt (L'.B.U a ⊓ L.B.U b) ↑(u a b) =
          valF M.pt (L'.B.U a ⊓ L'.B.U a') ↑(L'.B.g a a') *
            (valF M.pt (L.B.U b ⊓ L.B.U b') ↑(L.B.g b b'))⁻¹ *
              valF M.pt (L'.B.U a' ⊓ L.B.U b') ↑(u a' b') := by
        rw [hu a b ⟨z, hz.1⟩, hu a' b' ⟨z, hz.2⟩, he'.g_eq a a' ⟨z, hz.1.1, hz.2.1⟩,
          he.g_eq b b' ⟨z, hz.1.2, hz.2.2⟩]
        have := he.ne b
        have := he.ne b'
        have := he'.ne a
        have := he'.ne a'
        field_simp
      exact res_eq_mul_of_valF_eq M hW _ _ _ _ _ _ _ _ key
    · have hbot : ((L'.B.U a ⊓ L.B.U b) ⊓ (L'.B.U a' ⊓ L.B.U b') : M.Z.Opens) = ⊥ := by
        rw [← TopologicalSpace.Opens.coe_eq_empty]
        exact Set.not_nonempty_iff_eq_empty.mp hW
      exact Units.ext (@Subsingleton.elim _
        (CommRingCat.subsingleton_of_isTerminal (M.Z.sheaf.isTerminalOfEqEmpty hbot)) _ _)
  · intro σ a b y hya hyb
    rw [hφ σ a b y hya hyb]
    have hr : Set.range y.1 ⊆ ((L'.B.U a ⊓ L.B.U b : M.Z.Opens) : Set M.Z) := by
      rintro _ ⟨w, rfl⟩
      exact ⟨hya (show w ∈ (⊤ : (Sp ℂ).Opens) from trivial), hyb (show w ∈ (⊤ : (Sp ℂ).Opens) from trivial)⟩
    have hne : ((L'.B.U a ⊓ L.B.U b : M.Z.Opens) : Set M.Z).Nonempty := ⟨_, hr ⟨IsLocalRing.closedPoint ℂ, rfl⟩⟩
    have hev : ev M.s σ (L'.B.U a ⊓ L.B.U b) ↑(u a b) y = M.val y.1 (e b / e' a) :=
      (RatModel.val_eq hr (hu a b hne)).symm
    show _ = _ + Real.log (‖ev M.s σ (L'.B.U a ⊓ L.B.U b) ↑(u a b) y‖ ^ 2)
    rw [hev]
end PositivityTheory.UnitarySelfGeneration.FrameHeightScaling

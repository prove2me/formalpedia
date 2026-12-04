-- Prove2me | solution 1 for UpperTheory.Gal.W2.fibW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:07:34.896698+00:00
-- url     : https://prove2.me/submissions/09e6a692-ee71-40bc-a467-e15b767b1c04

import Definitions.hex_28.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_RootSumWOff
import Definitions.hex_4a.hex_30.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_ProdTy
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_KS_opT_zero_comb
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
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
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.KS.opT_zero_comb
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
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU Filter Topology
open scoped Matrix
open GlobalTheory.HodgeCoh GlobalTheory.CechDR Polynomial UpperTheory.Gal.W2
open scoped Classical in
private theorem prod_ty {F : Type} [Field F] {g : ℕ} [Fintype (F →+* ℂ)]
    (ty : Fin g → (F →+* ℂ)) (ev : Fin g → ℂ)
    (f : (F →+* ℂ) → ℂ → ℂ) :
    ∏ i, f (ty i) (ev i) = ∏ τ, ((evAt ty ev τ).map (f τ)).prod := by
  unfold evAt
  simp only [Multiset.map_map, Function.comp_def]
  rw [← Finset.prod_fiberwise Finset.univ ty (fun i => f (ty i) (ev i))]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun i hi => ?_
  simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [hi]
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU Filter Topology
open scoped Matrix
open GlobalTheory.HodgeCoh GlobalTheory.CechDR Polynomial UpperTheory.Gal.W2
open scoped Classical
namespace UpperTheory.Gal.W2
theorem _root_.solution :
    UpperTheory.Gal.W2.FibW := by
  intro F _ _ g n t₀ ε ty ev χ mu hcx hn heps hcard hrts hmu x y
  have invol := ComplexEmbedding.involutive_conjugate F
  obtain ⟨A, hA'⟩ : ∃ A : (F →+* ℂ) → ℂ,
      ∀ τ, A τ = ((evAt ty ev τ).map (fun r => 1 - τ x * (y * r))).prod := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B : (F →+* ℂ) → ℂ, ∀ τ, B τ =
      ((evAt ty ev (ComplexEmbedding.conjugate τ)).map
        (fun r => 1 - τ x * starRingEnd ℂ r)).prod := ⟨_, fun _ => rfl⟩
  have hA : ∏ i, (1 - ty i x * (y * ev i)) = ∏ τ, A τ := by
    simp only [hA']
    exact prod_ty ty ev (fun τ r => 1 - τ x * (y * r))
  have hB : starRingEnd ℂ (∏ i, (1 - ty i x * ev i)) = ∏ τ, B τ := by
    rw [map_prod]
    simp only [map_sub, map_one, map_mul]
    rw [prod_ty ty ev (fun τ r => 1 - starRingEnd ℂ (τ x) * starRingEnd ℂ r)]
    refine (Equiv.prod_comp (invol.toPerm _) _).symm.trans
      (Finset.prod_congr rfl fun τ _ => ?_)
    simp [hB', Function.Involutive.coe_toPerm, ComplexEmbedding.conjugate_coe_eq]
  have hmem : ComplexEmbedding.conjugate t₀ ∈ Finset.univ.erase t₀ :=
    Finset.mem_erase.2 ⟨hcx t₀, Finset.mem_univ _⟩
  have key : ∏ τ, (A τ * B τ) = A t₀ * B t₀ *
      (A (ComplexEmbedding.conjugate t₀) * B (ComplexEmbedding.conjugate t₀) *
        ∏ τ ∈ (Finset.univ.erase t₀).erase (ComplexEmbedding.conjugate t₀), (A τ * B τ)) := by
    rw [Finset.mul_prod_erase _ (fun τ => A τ * B τ) hmem,
      Finset.mul_prod_erase _ (fun τ => A τ * B τ) (Finset.mem_univ t₀)]
  have hrest : ∏ τ ∈ (Finset.univ.erase t₀).erase (ComplexEmbedding.conjugate t₀), (A τ * B τ) =
      ∏ τ ∈ (Finset.univ.erase t₀).erase (ComplexEmbedding.conjugate t₀),
        ((rts χ τ).map (fun r => 1 - τ x * (y ^ ε τ * r))).prod := by
    refine Finset.prod_congr rfl fun τ hτ => ?_
    have h1 : τ ≠ ComplexEmbedding.conjugate t₀ := (Finset.mem_erase.1 hτ).1
    have h2 : τ ≠ t₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hτ).2).1
    have h3 : ComplexEmbedding.conjugate τ ≠ t₀ := fun h => h1 (by rw [← h, invol])
    have h4 : ComplexEmbedding.conjugate τ ≠ ComplexEmbedding.conjugate t₀ :=
      fun h => h2 (invol.injective h)
    have he := heps τ h2 h1
    have hc1 : (evAt ty ev τ).card = n * ε τ := by simp [hcard, typeMult, h1, h2]
    have hc2 : (evAt ty ev (ComplexEmbedding.conjugate τ)).card =
        n * ε (ComplexEmbedding.conjugate τ) := by simp [hcard, typeMult, h3, h4]
    rw [hA', hB', hrts, evFull, Multiset.map_add, Multiset.prod_add, Multiset.map_map]
    rcases (by omega : ε τ = 0 ∧ ε (ComplexEmbedding.conjugate τ) = 1 ∨
        ε τ = 1 ∧ ε (ComplexEmbedding.conjugate τ) = 0) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, Nat.mul_zero, Multiset.card_eq_zero] at hc1
      rw [hc1, e1]
      simp [Function.comp_def]
    · rw [e2, Nat.mul_zero, Multiset.card_eq_zero] at hc2
      rw [hc2, e1]
      simp [Function.comp_def]
  have hr0 : (rts χ t₀).erase mu = (evAt ty ev (ComplexEmbedding.conjugate t₀)).map (starRingEnd ℂ) := by
    rw [hrts, evFull, hmu, Multiset.singleton_add, Multiset.erase_cons_head]
  have hpair : A t₀ * B t₀ * (A (ComplexEmbedding.conjugate t₀) * B (ComplexEmbedding.conjugate t₀)) =
      (1 - t₀ x * (y * mu)) * (((rts χ t₀).erase mu).map (fun r => 1 - t₀ x * r)).prod *
        ((1 - starRingEnd ℂ (t₀ x) * starRingEnd ℂ mu) *
          (((rts χ t₀).erase mu).map
            (fun r => 1 - starRingEnd ℂ (t₀ x) * (y * starRingEnd ℂ r))).prod) := by
    rw [hr0, hA', hA', hB', hB', invol t₀, hmu]
    simp only [Multiset.map_map, Function.comp_def, Multiset.map_singleton, Multiset.prod_singleton,
      ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj]
    ring
  rw [hA, hB, ← Finset.prod_mul_distrib, key, hrest]
  unfold fibW
  rw [← hpair]
  ring
end UpperTheory.Gal.W2

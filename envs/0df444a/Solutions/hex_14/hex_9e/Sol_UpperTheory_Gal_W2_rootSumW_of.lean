-- Prove2me | solution 1 for UpperTheory.Gal.W2.rootSumW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:46:24.471487+00:00
-- url     : https://prove2.me/submissions/40f92269-40f1-4057-bffa-013f5ec80e9c

import Definitions.hex_28.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_RootSumWOff
import Definitions.hex_86.hex_62.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYOffClrHolds
import Definitions.hex_2e.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PRootSumW
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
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
import Theorems.hex_22.hex_65.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Schur_rename_completeSymmetric_4ab9f77ac719
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_15.hex_2b.Thm_UpperTheory_Gal_Schur_FibreSum_holds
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
open scoped Classical
namespace UpperTheory.Gal.W2.RootSumScaling
open UpperTheory.Gal.Schur
variable {F : Type} [Field F] [NumberField F]
end UpperTheory.Gal.W2.RootSumScaling
private theorem sch_comp_perm {n : ℕ} (lam : Fin n → ℕ) (g : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    UpperTheory.Gal.Schur.sch lam (g ∘ e) = UpperTheory.Gal.Schur.sch lam g := by
  unfold UpperTheory.Gal.Schur.sch GroundTheory.Heights₂.Heights.RestTerms.schur
  rw [← MvPolynomial.aeval_rename, AlgHom.map_det]
  congr 2
  ext i j
  simp [GroundTheory.Heights₂.Heights.RestTerms.Schur.rename_completeSymmetric]
private theorem exists_perm_eq_comp_of_injective_of_surj {n : ℕ} (a b : Fin n → ℂ) (ha : Function.Injective a)
    (hsub : ∀ j, ∃ k, b k = a j) : ∃ e : Equiv.Perm (Fin n), a = b ∘ e := by
  choose f hf using hsub
  have hinj : Function.Injective f := by
    intro j j' h
    apply ha
    rw [← hf j, ← hf j', h]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  funext j
  simp [hf]
private theorem detOne_eq_mul_prod_erase {n : ℕ} (x : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    UpperTheory.Gal.Schur.detOne x v = (1 - x * v i) * ∏ k ∈ Finset.univ.erase i, (1 - x * v k) := by
  unfold UpperTheory.Gal.Schur.detOne
  exact (Finset.mul_prod_erase _ (fun k => 1 - x * v k) (Finset.mem_univ i)).symm
private theorem prod_map_erase_eq_prod_univ_erase {n : ℕ} (a : Fin n → ℂ) (ha : Function.Injective a) (i : Fin n)
    (f : ℂ → ℂ) :
    (Multiset.map f ((Multiset.map a Finset.univ.val).erase (a i))).prod =
      ∏ k ∈ Finset.univ.erase i, f (a k) := by
  rw [← Multiset.map_erase a ha, Multiset.map_map, ← Finset.erase_val]
  rfl
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU Filter Topology
open scoped Matrix
open GlobalTheory.HodgeCoh GlobalTheory.CechDR Polynomial UpperTheory.Gal.W2
open scoped Classical
open UpperTheory.Gal.W2.RootSumScaling
namespace UpperTheory.Gal.W2
theorem _root_.solution :
    UpperTheory.Gal.W2.RootSumW := by
  intro F _ _ n t₀ ε lam m hconj hlam
  obtain ⟨k₀, hk₀⟩ := UpperTheory.Gal.Schur.FibreSum_holds F ℂ n lam
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨c, hc, hsum⟩ := hk₀ k hk 2 two_ne_zero ∅
  refine ⟨c, fun α hα s => ⟨(hc α hα s).1, (hc α hα s).2.1⟩, ?_⟩
  intro χ r hsep hr y
  set t₁ := ComplexEmbedding.conjugate t₀ with ht₁
  have hinj : ∀ τ, Function.Injective (r τ) := by
    intro τ a b hab
    have hnd : (Multiset.map (r τ) Finset.univ.val).Nodup := by
      rw [← hr τ]
      exact Polynomial.nodup_roots hsep.map
    exact Multiset.inj_on_of_nodup_map hnd a (Finset.mem_univ a) b (Finset.mem_univ b) hab
  have hmap1 : χ.map t₁ = (χ.map t₀).map (starRingEnd ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  have hroot : ∀ j, ∃ k, r t₁ k = starRingEnd ℂ (r t₀ j) := by
    intro j
    have hmem : r t₀ j ∈ (χ.map t₀).roots := by
      change r t₀ j ∈ rts χ t₀
      rw [hr t₀]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    have hne : χ.map t₁ ≠ 0 := Polynomial.map_ne_zero hsep.ne_zero
    have hmem' : starRingEnd ℂ (r t₀ j) ∈ rts χ t₁ := by
      change _ ∈ (χ.map t₁).roots
      rw [Polynomial.mem_roots hne, hmap1]
      exact (Polynomial.isRoot_of_mem_roots hmem).map
    rw [hr t₁] at hmem'
    obtain ⟨k, -, hk⟩ := Multiset.mem_map.mp hmem'
    exact ⟨k, hk⟩
  obtain ⟨e, he⟩ := exists_perm_eq_comp_of_injective_of_surj (fun j => starRingEnd ℂ (r t₀ j)) (r t₁)
    (fun a b h => hinj t₀ ((starRingEnd ℂ).injective h)) hroot
  have h01 : t₀ ≠ t₁ := fun h => hconj h.symm
  set g : (F →+* ℂ) → Fin n → ℂ :=
    fun τ => if τ = t₁ then (fun j => starRingEnd ℂ (r t₀ j)) else r τ with hgdef
  have hg0 : g t₀ = r t₀ := by simp [hgdef, h01]
  have hg1 : g t₁ = fun j => starRingEnd ℂ (r t₀ j) := by simp [hgdef]
  have hgτ : ∀ τ, τ ≠ t₁ → g τ = r τ := fun τ h => by simp [hgdef, h]
  have hunit : ∀ i j : Fin n, j ≠ i → IsUnit (g t₀ j - g t₀ i) := by
    intro i j hji
    rw [hg0]
    exact (sub_ne_zero.mpr (fun h => hji (hinj t₀ h))).isUnit
  have key := (hsum ℂ t₀ t₁ h01 ε m g y).1 hlam hunit
  have hprod : ∏ τ, UpperTheory.Gal.Schur.sch (lam τ) (g τ) =
      ∏ τ, UpperTheory.Gal.Schur.sch (lam τ) (r τ) := by
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases h : τ = t₁
    · rw [h, hg1, he, sch_comp_perm]
    · rw [hgτ τ h]
  rw [← hprod, ← key]
  refine Finsupp.sum_congr fun α _ => ?_
  rw [smul_eq_mul]
  congr 1
  rw [hr t₀, Multiset.map_map]
  refine (Finset.sum_congr rfl fun i _ => ?_ :
    ∑ i, locW t₀ ε α y χ (r t₀ i) = _)
  have hB : ∀ f : ℂ → ℂ, (Multiset.map f ((rts χ t₀).erase (r t₀ i))).prod =
      ∏ k ∈ Finset.univ.erase i, f (r t₀ k) := fun f => by
    rw [hr t₀]
    exact prod_map_erase_eq_prod_univ_erase _ (hinj t₀) i f
  unfold locW
  rw [mul_comm, Finset.prod_comm]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    have hx0 : (algebraMap ℂ ℂ) (UpperTheory.Gal.Schur.resO t₀ (α s)) = t₀ (α s : F) := rfl
    have hx1 : (algebraMap ℂ ℂ) (UpperTheory.Gal.Schur.resO t₁ (α s)) = starRingEnd ℂ (t₀ (α s : F)) :=
      ComplexEmbedding.conjugate_coe_eq t₀ _
    have hA : UpperTheory.Gal.Schur.detOne ((algebraMap ℂ ℂ) (UpperTheory.Gal.Schur.resO t₀ (α s)))
        (UpperTheory.Gal.Schur.twist t₀ t₁ ε y i g t₀) =
        (1 - t₀ (α s : F) * (y * r t₀ i)) * ∏ k ∈ Finset.univ.erase i, (1 - t₀ (α s : F) * r t₀ k) := by
      rw [detOne_eq_mul_prod_erase _ _ i, hx0]
      have htw : UpperTheory.Gal.Schur.twist t₀ t₁ ε y i g t₀ = UpperTheory.Gal.Schur.scaleAt y i (r t₀) := by
        simp [UpperTheory.Gal.Schur.twist, hg0]
      rw [htw]
      congr 1
      · simp [UpperTheory.Gal.Schur.scaleAt]
      · refine Finset.prod_congr rfl fun k hk => ?_
        simp [UpperTheory.Gal.Schur.scaleAt, Finset.ne_of_mem_erase hk]
    have hC : UpperTheory.Gal.Schur.detOne ((algebraMap ℂ ℂ) (UpperTheory.Gal.Schur.resO t₁ (α s)))
        (UpperTheory.Gal.Schur.twist t₀ t₁ ε y i g t₁) =
        (1 - starRingEnd ℂ (t₀ (α s : F)) * starRingEnd ℂ (r t₀ i)) *
          ∏ k ∈ Finset.univ.erase i, (1 - starRingEnd ℂ (t₀ (α s : F)) * (y * starRingEnd ℂ (r t₀ k))) := by
      rw [detOne_eq_mul_prod_erase _ _ i, hx1]
      have htw : UpperTheory.Gal.Schur.twist t₀ t₁ ε y i g t₁ =
          UpperTheory.Gal.Schur.scaleOff y i (fun j => starRingEnd ℂ (r t₀ j)) := by
        simp [UpperTheory.Gal.Schur.twist, hg1, h01.symm]
      rw [htw]
      congr 1
      · simp [UpperTheory.Gal.Schur.scaleOff]
      · refine Finset.prod_congr rfl fun k hk => ?_
        simp [UpperTheory.Gal.Schur.scaleOff, Finset.ne_of_mem_erase hk]
    have hE : ∀ τ ∈ (Finset.univ.erase t₀).erase t₁,
        (Multiset.map (fun z => 1 - τ (α s : F) * (y ^ ε τ * z)) (rts χ τ)).prod =
          UpperTheory.Gal.Schur.detOne ((algebraMap ℂ ℂ) (UpperTheory.Gal.Schur.resO τ (α s)))
            (UpperTheory.Gal.Schur.twist t₀ t₁ ε y i g τ) := by
      intro τ hτ
      have hτ1 := Finset.ne_of_mem_erase hτ
      have hτ0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hτ)
      rw [hr τ, Multiset.map_map]
      have htw : UpperTheory.Gal.Schur.twist t₀ t₁ ε y i g τ = fun k => y ^ ε τ * r τ k := by
        simp [UpperTheory.Gal.Schur.twist, hτ0, hτ1, hgτ τ hτ1]
      rw [htw]
      rfl
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ t₁⟩),
      hA, hC, ← Finset.prod_congr rfl hE]
    unfold fibW
    rw [hB, hB]
    ring
  · unfold ballW
    rw [hB, hg0]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Ring.inverse_eq_inv', div_eq_mul_inv]
end UpperTheory.Gal.W2

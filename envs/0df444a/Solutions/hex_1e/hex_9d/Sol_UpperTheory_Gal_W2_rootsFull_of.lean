-- Prove2me | solution 1 for UpperTheory.Gal.W2.rootsFull_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:32.889687+00:00
-- url     : https://prove2.me/submissions/ca9da8be-1d4b-423e-ba47-17cfcd51a564

import Definitions.hex_28.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_RootSumWOff
import Definitions.hex_2f.hex_81.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PRootsFull
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
private theorem pow_mul_Sb {g : ℕ} {H Sb : Matrix (Fin g) (Fin g) ℂ} {ev : Fin g → ℂ}
    (h : H * Sb = Sb * Matrix.diagonal ev) (i : ℕ) :
    H ^ i * Sb = Sb * Matrix.diagonal (fun j => ev j ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [_root_.pow_succ, _root_.mul_assoc, h, ← _root_.mul_assoc, ih, _root_.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    simp only [_root_.pow_succ]
private theorem sum_mul_Sb {F : Type} [Field F] [NumberField F] {O : Type} [Ring O] {g : ℕ}
    {ρ : O →+* Matrix (Fin g) (Fin g) ℂ} {a : 𝓞 F →+* O} {H Sb : Matrix (Fin g) (Fin g) ℂ}
    {ty : Fin g → (F →+* ℂ)} {ev : Fin g → ℂ} (hD : IsDiag a ρ H Sb ty ev) (q : (𝓞 F)[X]) :
    (q.sum fun i b => ρ (a b) * H ^ i) * Sb =
      Sb * Matrix.diagonal (fun j => ((q.map (algebraMap (𝓞 F) F)).map (ty j)).eval (ev j)) := by
  obtain ⟨-, hc, hH⟩ := hD
  have key : ∀ (i : ℕ) (b : 𝓞 F), ρ (a b) * H ^ i * Sb =
      Sb * Matrix.diagonal (fun j => ty j (b : F) * ev j ^ i) := by
    intro i b
    rw [_root_.mul_assoc, pow_mul_Sb hH i, ← _root_.mul_assoc, hc b, _root_.mul_assoc,
      Matrix.diagonal_mul_diagonal]
  simp only [Polynomial.sum_def, Finset.sum_mul, key, ← Finset.mul_sum]
  congr 1
  ext k l
  simp only [Matrix.sum_apply, Matrix.diagonal_apply, Polynomial.map_map, Polynomial.eval_map,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  split_ifs with hkl
  · subst hkl
    rfl
  · simp
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU Filter Topology
open scoped Matrix
open GlobalTheory.HodgeCoh GlobalTheory.CechDR Polynomial UpperTheory.Gal.W2
namespace UpperTheory.Gal.W2
theorem _root_.solution :
    UpperTheory.Gal.W2.TypeCount → UpperTheory.Gal.W2.PowSumRat → UpperTheory.Gal.W2.NewtonPoly → UpperTheory.Gal.W2.KillsMat → UpperTheory.Gal.W2.RootsFull := by
  intro hTC hPS hNP hKM F _ _ O _ bar g ρ a n t₀ ε hS D P₀ hP ga H hga Sb ty ev hD χ hχ hdeg τ
  have hcard : ∀ σ, (evFull ty ev σ).card = n :=
    fun σ => (hTC F O bar g ρ a n t₀ ε hS H Sb ty ev hD σ).2
  obtain ⟨ψ, hψm, hψd, hψ⟩ :=
    hNP F n (evFull ty ev) hcard (hPS F O bar g ρ a D P₀ hP ga H hga Sb ty ev hD)
  obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors (𝓞 F)) ψ
  set q := IsLocalization.integerNormalization (nonZeroDivisors (𝓞 F)) ψ
  have hb' : q.map (algebraMap (𝓞 F) F) = Polynomial.C (algebraMap (𝓞 F) F (b : 𝓞 F)) * ψ := by
    rw [hb, Polynomial.C_mul', algebraMap_smul]
  have h0 : (fun j => ((q.map (algebraMap (𝓞 F) F)).map (ty j)).eval (ev j)) = 0 := by
    funext j
    have hmem : ev j ∈ evFull ty ev (ty j) :=
      Multiset.mem_add.2 (Or.inl (Multiset.mem_map.2 ⟨j, by simp, rfl⟩))
    rw [hb', Polynomial.map_mul, Polynomial.eval_mul, hψ (ty j), Polynomial.eval_multiset_prod,
      Pi.zero_apply]
    apply mul_eq_zero_of_right
    apply Multiset.prod_eq_zero
    rw [Multiset.map_map]
    exact Multiset.mem_map.2 ⟨ev j, hmem, by simp⟩
  have h1 := sum_mul_Sb hD q
  rw [h0, show Matrix.diagonal (0 : Fin g → ℂ) = 0 from Matrix.diagonal_zero,
    Matrix.mul_zero] at h1
  have hu : IsUnit Sb.det := isUnit_iff_ne_zero.mpr hD.1
  have hsum : (q.sum fun i c => ρ (a c) * H ^ i) = 0 := by
    rw [← Matrix.mul_one (q.sum fun i c => ρ (a c) * H ^ i), ← Matrix.mul_nonsing_inv Sb hu,
      ← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have hk := (hKM F O bar g ρ a D P₀ hP ga H hga q).2 hsum
  have hdvd : χ ∣ ψ := by
    have := (hχ.2 q).1 hk
    rw [hb'] at this
    have hne : algebraMap (𝓞 F) F (b : 𝓞 F) ≠ 0 :=
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
    exact (Polynomial.dvd_C_mul hne).1 this
  have heq : ψ = χ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hχ.1 hψm hdvd (by rw [hψd, hdeg])
  show (Polynomial.map τ χ).roots = _
  rw [← heq, hψ τ, Polynomial.roots_multiset_prod_X_sub_C]
end UpperTheory.Gal.W2

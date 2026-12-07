-- Prove2me | solution 1 for GlobalTheory.CartierHomotopy.cartier_projector_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:41:23.367788+00:00
-- url     : https://prove2.me/submissions/3ef02f83-91ac-49c2-865d-10084702a542

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_49.hex_ab.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_EulerContractionCartanFormula
import Definitions.hex_ed.hex_c4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionPthPower
import Definitions.hex_b1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTopStatement
import Definitions.hex_97.hex_4f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionProperties
import Theorems.hex_23.hex_c3.Thm_GlobalTheory_CartierHomotopy_extD_extD
import Theorems.hex_2f.hex_1c.Thm_GlobalTheory_CartierHomotopy_one_sub_pow_act
import Theorems.hex_f2.hex_a8.Thm_GlobalTheory_CartierHomotopy_prod_act
import Theorems.hex_f4.hex_94.Thm_GlobalTheory_CartierHomotopy_dK_pow_char
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_61.hex_3a.Thm_GlobalTheory_LogDR_dlogBasis_apply
import Theorems.hex_4c.hex_27.Thm_GlobalTheory_LogDR_extD_apply
import Theorems.hex_e4.hex_da.Thm_GlobalTheory_LogDR_logWedge_basis
import Theorems.hex_17.hex_d2.Thm_GlobalTheory_ProjFn_projector_pthPow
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
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c3.hex_a3.Thm_GlobalTheory_euler_cartan_logWedge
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
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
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
open GlobalTheory GlobalTheory.LogDR
namespace GlobalTheory.CartierHomotopy
variable {K : Type} [Field K]
end GlobalTheory.CartierHomotopy
namespace GlobalTheory.CartierHomotopy
private theorem dDR_iota_dlog_eq_zero (K : Type) [Field K] (u : Kˣ) :
    CechDR.dDR ℤ K (ExteriorAlgebra.ι K (dlog u)) = 0 := by
  have h1 : (ExteriorAlgebra.ι K (dlog u) : CechDR.DR ℤ K) =
      ((u : K)⁻¹) • CechDR.ι1 (KaehlerDifferential.D ℤ K (u : K)) := by
    show ExteriorAlgebra.ι K (((u⁻¹ : Kˣ) : K) • KaehlerDifferential.D ℤ K (u : K)) = _
    rw [map_smul, Units.val_inv_eq_inv_val]
  rw [h1, CechDR.dDR_smul, CechDR.dDR_D, smul_zero, add_zero, Derivation.leibniz_inv, map_smul,
    smul_mul_assoc]
  have h2 : (CechDR.ι1 (KaehlerDifferential.D ℤ K (u : K)) : CechDR.DR ℤ K) *
      CechDR.ι1 (KaehlerDifferential.D ℤ K (u : K)) = 0 := ExteriorAlgebra.ι_sq_zero _
  rw [h2, smul_zero]
private theorem dDR_prod_dlog_eq_zero_and_euler_contraction (K : Type) [Field K] {n : ℕ} (x : Fin n → Kˣ) (I : Finset (Fin n)) :
    extD K (logWedge x I) = 0 := by
  rw [extD_apply]
  show CechDR.dDR ℤ K (((I.sort (· ≤ ·)).map (fun j => ExteriorAlgebra.ι K (dlog (x j)))).prod) = 0
  generalize I.sort (· ≤ ·) = l
  induction l with
  | nil =>
    have h := CechDR.dDR_algebraMap (R := ℤ) (B := K) 1
    rw [map_one, Derivation.map_one_eq_zero, map_zero] at h
    exact h
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [CechDR.dDR_mul, ih, dDR_iota_dlog_eq_zero, mul_zero, zero_mul, add_zero]
private theorem exists_dual_basis_dlog_of_isCoord (K : Type) [Field K] {n : ℕ} (x : Fin n → Kˣ) (hx : IsCoord x) :
    ∃ φ : Fin n → Module.Dual K Ω[K⁄ℤ], (∀ i j, φ i (dlog (x j)) = if i = j then 1 else 0) ∧
      ∀ v, ∑ i, φ i v • dlog (x i) = v := by
  refine ⟨fun i => (dlogBasis x hx).coord i, ?_, ?_⟩
  · intro i j
    show (dlogBasis x hx).coord i (dlog (x j)) = _
    rw [← dlogBasis_apply x hx j, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases h : i = j
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  · intro v
    conv_rhs => rw [← (dlogBasis x hx).sum_repr v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dlogBasis_apply]
    rfl
private theorem addMonoidEnd_pow_mem_of_mapsTo {M : Type} [AddCommGroup M] (f : AddMonoid.End M) (S : AddSubgroup M)
    (hf : ∀ η ∈ S, f η ∈ S) (k : ℕ) : ∀ η ∈ S, (f ^ k) η ∈ S := by
  induction k with
  | zero => exact fun η hη => hη
  | succ k ih =>
    intro η hη
    rw [pow_succ']
    exact hf _ (ih η hη)
private theorem homotopy_maps_filtration_of_list_maps {M : Type} [AddCommGroup M] (d : AddMonoid.End M)
    (l : List (AddMonoid.End M × AddMonoid.End M))
    (hX : ∀ a ∈ l, a.1 = d * a.2 + a.2 * d) (hc : ∀ a ∈ l, Commute d a.1) :
    ∃ h : AddMonoid.End M, 1 - (l.map (fun a => 1 - a.1)).prod = d * h + h * d ∧
      ∀ T : ℕ → AddSubgroup M, (∀ a ∈ l, (∀ q, ∀ η ∈ T (q + 1), a.2 η ∈ T q) ∧
        (∀ η ∈ T 0, a.2 η = 0) ∧ ∀ q, ∀ η ∈ T q, a.1 η ∈ T q) →
      (∀ q, ∀ η ∈ T (q + 1), h η ∈ T q) ∧ (∀ η ∈ T 0, h η = 0) ∧
        ∀ q, ∀ η ∈ T q, ((l.map (fun a => 1 - a.1)).prod : AddMonoid.End M) η ∈ T q := by
  induction l with
  | nil =>
    refine ⟨0, by simp, fun T _ => ⟨fun q η _ => zero_mem _, fun _ _ => rfl, fun q η hη => hη⟩⟩
  | cons a l ih =>
    obtain ⟨h', hh', hT'⟩ := ih (fun b hb => hX b (List.mem_cons_of_mem _ hb))
      (fun b hb => hc b (List.mem_cons_of_mem _ hb))
    have hPc : Commute d (l.map (fun a => 1 - a.1)).prod := by
      apply Commute.list_prod_right
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      exact (Commute.one_right d).sub_right (hc b (List.mem_cons_of_mem _ hb))
    generalize hP : (l.map (fun a => 1 - a.1)).prod = P at hh' hT' hPc
    have hXa := hX a List.mem_cons_self
    refine ⟨h' + a.2 * P, ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, hP]
      have e1 : a.2 * d * P = a.2 * P * d := by rw [mul_assoc, hPc.eq, ← mul_assoc]
      calc (1 : AddMonoid.End M) - (1 - a.1) * P = (1 - P) + a.1 * P := by noncomm_ring
        _ = d * h' + h' * d + (d * a.2 * P + a.2 * d * P) := by rw [hh', hXa]; noncomm_ring
        _ = d * (h' + a.2 * P) + (h' + a.2 * P) * d := by rw [e1]; noncomm_ring
    · intro T hT
      obtain ⟨h1, h2, h3⟩ := hT' T (fun b hb => hT b (List.mem_cons_of_mem _ hb))
      obtain ⟨a1, a2, a3⟩ := hT a List.mem_cons_self
      refine ⟨?_, ?_, ?_⟩
      · intro q η hη
        show h' η + a.2 (P η) ∈ T q
        exact add_mem (h1 q η hη) (a1 q _ (h3 (q + 1) η hη))
      · intro η hη
        show h' η + a.2 (P η) = 0
        rw [h2 η hη, a2 _ (h3 0 η hη), add_zero]
      · intro q η hη
        simp only [List.map_cons, List.prod_cons, hP]
        show P η - a.1 (P η) ∈ T q
        exact sub_mem (h3 q η hη) (a3 q _ (h3 q η hη))
end GlobalTheory.CartierHomotopy
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.CartierHomotopy
namespace GlobalTheory.CartierHomotopy
theorem _root_.solution : ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (x : Fin n → Kˣ), IsCoord x → ∃ (h Q : abelian₂ K →+ abelian₂ K) (π : K →+ K), (∀ η, η - Q η = extD K (h η) + h (extD K η)) ∧ (∀ c I, Q (c • logWedge x I) = π c • logWedge x I) ∧ (∀ c, ∃ g : K, π c = g ^ p) ∧ (∀ g : K, π (g ^ p) = g ^ p) ∧ (∀ η, Q (extD K η) = 0) ∧ ∀ T : ℕ → AddSubgroup (abelian₂ K), (∀ q, ∀ η ∈ T q, extD K η ∈ T (q + 1)) → (∀ i θ, IsEulerContraction x i θ → (∀ q, ∀ η ∈ T (q + 1), θ η ∈ T q) ∧ ∀ η ∈ T 0, θ η = 0) → (∀ q, ∀ η ∈ T (q + 1), h η ∈ T q) ∧ (∀ η ∈ T 0, h η = 0) ∧ ∀ q, ∀ η ∈ T q, Q η ∈ T q := by
  intro K _ p _ _ n x hx
  have hpr : p.Prime := Fact.out
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = m + 1 := ⟨p - 2, by have := hpr.two_le; omega⟩
  obtain ⟨φ, hφ, hsum⟩ := exists_dual_basis_dlog_of_isCoord K x hx
  let D : Fin n → Derivation ℤ K K := fun i => (φ i).compDer (KaehlerDifferential.D ℤ K)
  have hDapp : ∀ i c, D i c = φ i (KaehlerDifferential.D ℤ K c) := fun _ _ => rfl
  have hd : ∀ c, dK c = ∑ j, D j c • dlog (x j) := fun c => (hsum _).symm
  have hD : ∀ i j, D i (x j : K) = if i = j then (x j : K) else 0 := by
    intro i j
    rw [hDapp]
    have e : KaehlerDifferential.D ℤ K (x j : K) = (x j : K) • dlog (x j) := by
      show _ = (x j : K) • (((x j)⁻¹ : Kˣ) : K) • KaehlerDifferential.D ℤ K (x j : K)
      rw [smul_smul, Units.mul_inv, one_smul]
    rw [e, map_smul, hφ, smul_eq_mul]
    split_ifs <;> simp
  let θ : Fin n → (abelian₂ K →ₗ[K] abelian₂ K) := fun i =>
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K Ω[K⁄ℤ])) (φ i)
  have hθ : ∀ i, IsEulerContraction x i (θ i) := by
    intro i
    refine ⟨CliffordAlgebra.contractLeft_one _ _, ?_, ?_⟩
    · intro v η
      show CliffordAlgebra.contractLeft (φ i) (CliffordAlgebra.ι 0 v * η) =
        CliffordAlgebra.contractLeft (φ i) (CliffordAlgebra.ι 0 v) * η -
          CliffordAlgebra.ι 0 v * CliffordAlgebra.contractLeft (φ i) η
      rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, Algebra.smul_def]
    · intro j
      show CliffordAlgebra.contractLeft (φ i) (CliffordAlgebra.ι 0 (dlog (x j))) = _
      rw [CliffordAlgebra.contractLeft_ι, hφ]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [if_neg hij, if_neg (Ne.symm hij), map_zero]
  let dE : AddMonoid.End (abelian₂ K) := extD K
  let θE : Fin n → AddMonoid.End (abelian₂ K) := fun i => (θ i).toAddMonoidHom
  let LE : Fin n → AddMonoid.End (abelian₂ K) := fun i => dE * θE i + θE i * dE
  have hdd : dE * dE = 0 := AddMonoidHom.ext fun η => extD_extD η
  have hcomm : ∀ i, Commute dE (LE i) := by
    intro i
    show dE * (dE * θE i + θE i * dE) = (dE * θE i + θE i * dE) * dE
    rw [mul_add, add_mul, ← mul_assoc, hdd, zero_mul, mul_assoc (θE i), hdd, mul_zero, zero_add,
      add_zero, mul_assoc]
  let pairs : List (AddMonoid.End (abelian₂ K) × AddMonoid.End (abelian₂ K)) :=
    List.ofFn fun i => (LE i ^ (p - 1), θE i * LE i ^ m)
  have hX : ∀ a ∈ pairs, a.1 = dE * a.2 + a.2 * dE := by
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    show LE i ^ (p - 1) = dE * (θE i * LE i ^ m) + θE i * LE i ^ m * dE
    rw [hm, pow_succ', mul_assoc (θE i), ((hcomm i).pow_right m).eq.symm]
    show (dE * θE i + θE i * dE) * LE i ^ m = _
    noncomm_ring
  have hc : ∀ a ∈ pairs, Commute dE a.1 := by
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact (hcomm i).pow_right _
  obtain ⟨h, hh, hT⟩ := homotopy_maps_filtration_of_list_maps dE pairs hX hc
  let Q : AddMonoid.End (abelian₂ K) := (pairs.map (fun a => 1 - a.1)).prod
  let Dend : Fin n → AddMonoid.End K := fun i => (D i).toLinearMap.toAddMonoidHom
  let π : AddMonoid.End K := (List.ofFn fun i => 1 - Dend i ^ (p - 1)).prod
  obtain ⟨hπ1, hπ2⟩ := ProjFn.projector_pthPow K p n x D hx hd hD π rfl
  have hQeq : Q =
      ((List.finRange n).map fun i => 1 - LE i ^ (p - 1)).prod := by
    show ((List.ofFn fun i => (LE i ^ (p - 1), θE i * LE i ^ m)).map (fun a => 1 - a.1)).prod = _
    rw [List.map_ofFn, List.ofFn_eq_map]
    rfl
  have hπeq : π = ((List.finRange n).map fun i => 1 - Dend i ^ (p - 1)).prod := by
    show (List.ofFn fun i => 1 - Dend i ^ (p - 1)).prod = _
    rw [List.ofFn_eq_map]
  have hLact : ∀ I i c, LE i (c • logWedge x I) = Dend i c • logWedge x I := by
    intro I i c
    exact euler_cartan_logWedge K n x i (θ i) (hθ i) c (fun j => D j c) I (hd c)
  have hQact : ∀ c I, Q (c • logWedge x I) =
      π c • logWedge x I := by
    intro c I
    rw [hQeq, hπeq]
    exact prod_act (fun i => 1 - LE i ^ (p - 1)) (fun i => 1 - Dend i ^ (p - 1)) (logWedge x I)
      (fun i c => one_sub_pow_act (LE i) (Dend i) _ (hLact I i) (p - 1) c) (List.finRange n) c
  refine ⟨h, Q, π, ?_, hQact, hπ1, hπ2, ?_, ?_⟩
  · intro η
    exact congrArg (fun f : AddMonoid.End (abelian₂ K) => f η) hh
  · intro η
    have hQc : Commute dE Q := by
      apply Commute.list_prod_right
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      exact (Commute.one_right dE).sub_right (hc b hb)
    have e1 : Q (extD K η) = dE (Q η) :=
      (congrArg (fun f : AddMonoid.End (abelian₂ K) => f η) hQc.eq).symm
    refine e1.trans ?_
    have hb := logWedge_basis K n x hx
    let b := Module.Basis.mk hb.1 (by rw [hb.2])
    rw [← b.sum_repr η, map_sum, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [Module.Basis.mk_apply, hQact]
    obtain ⟨g, hg⟩ := hπ1 (b.repr η I)
    show extD K (π (b.repr η I) • logWedge x I) = 0
    rw [hg, extD_apply, CechDR.dDR_smul, ← extD_apply, dDR_prod_dlog_eq_zero_and_euler_contraction, smul_zero, add_zero]
    have hz : KaehlerDifferential.D ℤ K (g ^ p) = 0 := dK_pow_char p g
    rw [hz, map_zero, zero_mul]
  · intro T hdT hθT
    apply hT T
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨hθ1, hθ0⟩ := hθT i (θ i) (hθ i)
    have hLT : ∀ q, ∀ η ∈ T q, LE i η ∈ T q := by
      intro q η hη
      show extD K (θ i η) + θ i (extD K η) ∈ T q
      refine add_mem ?_ (hθ1 q _ (hdT q η hη))
      cases q with
      | zero => rw [hθ0 η hη, map_zero]; exact zero_mem _
      | succ q => exact hdT q _ (hθ1 q η hη)
    refine ⟨?_, ?_, ?_⟩
    · intro q η hη
      show θ i ((LE i ^ m) η) ∈ T q
      exact hθ1 q _ (addMonoidEnd_pow_mem_of_mapsTo (LE i) (T (q + 1)) (hLT (q + 1)) m η hη)
    · intro η hη
      show θ i ((LE i ^ m) η) = 0
      exact hθ0 _ (addMonoidEnd_pow_mem_of_mapsTo (LE i) (T 0) (hLT 0) m η hη)
    · intro q η hη
      exact addMonoidEnd_pow_mem_of_mapsTo (LE i) (T q) (hLT q) (p - 1) η hη
end GlobalTheory.CartierHomotopy

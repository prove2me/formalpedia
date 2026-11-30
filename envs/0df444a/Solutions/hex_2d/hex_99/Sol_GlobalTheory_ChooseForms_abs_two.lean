-- Prove2me | solution 1 for GlobalTheory.ChooseForms.abs_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:11:26.29288+00:00
-- url     : https://prove2.me/submissions/6f9e9028-ddd3-424d-8cfc-92454c348c0a

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlternatingFormLeftCorankLeOneStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
import Theorems.hex_a4.hex_0a.Thm_GlobalTheory_ChooseForms_sum_symm_alt
import Theorems.hex_70.hex_82.Thm_GlobalTheory_ChooseForms_core
import Theorems.hex_a9.hex_5a.Thm_GlobalTheory_ChooseForms_exists_lift
import Theorems.hex_52.hex_ab.Thm_GlobalTheory_ChooseForms_twH_twH
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f4.hex_81.Thm_GlobalTheory_T_exists_alternating_form_left_corank_le_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ChooseForms
variable {K : Type} [Field K] [TopologicalSpace K] [DiscreteTopology K] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] {r : ℕ}
variable {ρ : Representation K Γ (Fin r → K)}
variable {ρ' : Representation K Γ (Fin r → K)} (cj : Γ →* Γ) (hcj : Continuous cj) (ε : Γ → K)
  (hε : ∀ g v w, ρ g v ⬝ᵥ ρ' g w = ε g * (v ⬝ᵥ w)) (hεc : ∀ g, ε (cj g) = ε g)
  (L : Subgroup Γ) (ho : IsOpen (L : Set Γ)) (hn : L.Normal) (hc : ∀ g ∈ L, cj g ∈ L)
  (hL : ∀ g ∈ L, ρ g = 1) (hL' : ∀ g ∈ L, ρ' g = 1)
omit [IsTopologicalGroup Γ]
include hcj hε hεc
namespace GlobalTheory.ChooseForms
theorem _root_.solution (hcc : ∀ g, cj (cj g) = g) (A : (Fin r → K) ≃ₗ[K] (Fin r → K))
    (hA : ∀ g m, A (ρ (cj g) m) = ρ' g (A m))
    (S : Submodule K (H1 ρ)) (S' : Submodule K (H1 ρ')) [Module.Finite K S] [Module.Finite K S']
    (hd : Module.finrank K S = Module.finrank K S') :
    ∃ R₀ : ℕ, ∀ L : Subgroup Γ, IsOpen (L : Set Γ) → L.Normal → (∀ g ∈ L, cj g ∈ L) → (∀ g ∈ L, ρ g = 1) →
      (∀ g ∈ L, ρ' g = 1) →
      (∀ (n : ℕ) (x : Fin n → Z1 ρ) (y : Fin n → Z1 ρ'),
        LinearIndependent K (fun a => (Submodule.Quotient.mk (x a) : H1 ρ)) →
        (∀ a g, (y a).1 (cj g) = A ((x a).1 g)) → ∀ c : Fin n → Fin n → K,
        (∀ h ∈ L, ∑ a, ∑ b, c a b * fm cj (x a) (y b) h = 0) → ∀ a b, c a b = c b a) →
      ∃ (h : Fin R₀ → Γ) (U : Subgroup Γ), (∀ a, h a ∈ L) ∧ IsOpen (U : Set Γ) ∧
        U.Normal ∧ ∀ (R : ℕ) (φ : Fin R → Γ), (∀ a, ∃ b g, g * φ b * g⁻¹ * (h a)⁻¹ ∈ U) → Body cj S S' φ 1 := by
  classical
  have hA' : ∀ g m, A.symm.toLinearMap (ρ' (cj g) m) = ρ g (A.symm.toLinearMap m) := fun g m => by
    apply A.injective
    have := hA (cj g) (A.symm m)
    rw [hcc] at this
    simp [this]
  let C : H1 ρ' ≃ₗ[K] H1 ρ := LinearEquiv.ofLinear (twH cj hcj A.symm.toLinearMap hA') (twH cj hcj A.toLinearMap hA)
    (LinearMap.ext fun ξ => twH_twH cj hcj hcc _ _ hA hA' A.symm_apply_apply ξ)
    (LinearMap.ext fun ξ => twH_twH cj hcj hcc _ _ hA' hA A.apply_symm_apply ξ)
  let S₂ : Submodule K (H1 ρ) := S'.map C.toLinearMap
  let T : Submodule K (H1 ρ) := S ⊔ S₂
  refine ⟨Module.finrank K T * Module.finrank K T, fun L ho hn hc hL hL' hsp => ?_⟩
  obtain ⟨ω, hω0, hω⟩ := GlobalTheory.T.exists_alternating_form_left_corank_le_one K T (S.comap T.subtype) (S₂.comap T.subtype) (by
    rw [(Submodule.comapSubtypeEquivOfLe (le_sup_left : S ≤ T)).finrank_eq,
      (Submodule.comapSubtypeEquivOfLe (le_sup_right : S₂ ≤ T)).finrank_eq, hd]
    exact (LinearEquiv.finrank_map_eq C S').symm)
  let bT := Module.finBasis K T
  obtain ⟨x, -, hxl, hxs⟩ := exists_lift T bT
  obtain ⟨h, U, h1, h2, h3, h4⟩ := core cj hcj ε hε hεc L ho hn hc hL hL' x
    (fun a => twZ cj hcj A.toLinearMap hA (x a)) (fun a b => ω (bT a) (bT b))
    fun c hc => sum_symm_alt c _ (hsp _ x _ hxl (fun a g => by
        change A ((x a).1 (cj (cj g))) = _
        rw [hcc]) c hc) (fun a => hω0 _) fun a b => by
      have := hω0 (bT a + bT b)
      simp only [map_add, LinearMap.add_apply, hω0, zero_add, add_zero] at this
      rw [add_comm]; exact this
  refine ⟨h, U, h1, h2, h3, fun R φ hφ => ?_⟩
  obtain ⟨c, hc⟩ := h4 R φ hφ
  refine ⟨c, fun x₀ hx₀ h0 hli => ?_⟩
  let t : Fin 2 → T := fun a => ⟨_, (le_sup_left : S ≤ T) (hx₀ a)⟩
  refine hω t hx₀ (fun a t' ht' => ?_) (LinearIndependent.of_comp T.subtype hli)
  obtain ⟨η, hη, hηt⟩ := ht'
  obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective _ η
  have e : (Submodule.Quotient.mk y₀ : H1 ρ') = ∑ b, bT.repr t' b •
      (Submodule.Quotient.mk (twZ cj hcj A.toLinearMap hA (x b)) : H1 ρ') := by
    have e1 : (Submodule.Quotient.mk y₀ : H1 ρ') = C.symm (t' : H1 ρ) := by
      rw [LinearEquiv.eq_symm_apply]; exact hηt
    rw [e1, hxs t', map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul]
    rfl
  have := hc (x₀ a) y₀ _ _ (hxs (t a)) e
  rw [h0 a y₀ hη] at this
  rw [← bT.sum_repr (t a), ← bT.sum_repr t']
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
end GlobalTheory.ChooseForms

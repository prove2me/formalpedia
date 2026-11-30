-- Prove2me | solution 1 for GlobalTheory.HerrClass.exists_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:56:28.86382+00:00
-- url     : https://prove2.me/submissions/6ffe72f2-5d43-4154-87dd-3e0884c50b8e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory GlobalTheory.HerrClass
variable {O G Γ M D : Type} [CommRing O] [Group G] [CommGroup Γ] [AddCommGroup M] [Module O M]
  [AddCommGroup D] [Module O D]
namespace GlobalTheory.HerrClass
theorem _root_.solution (a : G → M →ₗ[O] M) (hmul : ∀ g h x, a (g * h) x = a g (a h x))
    (φ : M →ₗ[O] M) (hφ : ∀ g x, φ (a g x) = a g (φ x))
    (r : G →* Γ) (j : D →ₗ[O] M) (hj : Function.Injective j)
    (φD : D →ₗ[O] D) (γD : Γ → D →ₗ[O] D) (hjφ : ∀ x, j (φD x) = φ (j x))
    (hjγ : ∀ g x, j (γD (r g) x) = a g (j x))
    (deca : ∀ y, (∀ g, r g = 1 → a g y = y) → ∃ d, (∀ g, r g = 1 → a g d = d) ∧
      y - (φ d - d) ∈ LinearMap.range j)
    (decb : ∀ z, (∀ g, r g = 1 → a g z = z) → φ z - z ∈ LinearMap.range j → z ∈ LinearMap.range j)
    (Δ : Finset Γ) (hΔm : ∀ x ∈ Δ, ∀ y ∈ Δ, x * y ∈ Δ) (hΔi : ∀ x ∈ Δ, x⁻¹ ∈ Δ)
    (hl : ∀ δ ∈ Δ, ∃ g, r g = δ) (hu : IsUnit (Δ.card : O)) (γ : Γ) (hγ : ∃ g, r g = γ)
    (c : G → M) (hc : ∀ g h, c (g * h) = c g + a g (c h)) (hcφ : ∀ g, φ (c g) = c g)
    (b₀ : M) (hb₀ : ∀ g, r g = 1 → c g = a g b₀ - b₀) :
    ∃ (y z : D) (b : M), φ b - b = j y ∧ γD γ y - y = φD z - z ∧
      (∀ δ ∈ Δ, γD δ y = y ∧ γD δ z = z) ∧
      (∀ g, r g ∈ Δ → c g = -(a g b - b)) ∧ (∀ g, r g = γ → c g = j z - (a g b - b)) := by
  classical

  have key : ∀ (b : M) (y : D), φ b - b = j y → (∀ g, r g = 1 → c g + (a g b - b) = 0) →
      (∀ g g', r g = r g' → c g + (a g b - b) = c g' + (a g' b - b)) ∧
      (∀ g, ∃ e, j e = c g + (a g b - b)) := by
    intro b y hb h0
    have h1 : ∀ g g', r g = r g' → c g + (a g b - b) = c g' + (a g' b - b) := by
      intro g g' h
      have e : g' = g * (g⁻¹ * g') := by group
      have h2 := h0 (g⁻¹ * g') (by rw [map_mul, map_inv, h, inv_mul_cancel])
      have h3 := congrArg (a g) h2
      rw [map_add, map_sub, map_zero] at h3
      rw [e, hc, hmul]
      linear_combination (norm := abel) -h3
    refine ⟨h1, fun g => decb _ (fun h hh => ?_) ⟨γD (r g) y - y, ?_⟩⟩
    · have h2 := h1 (h * g) g (by rw [map_mul, hh, one_mul])
      have h3 := h0 h hh
      rw [hc, hmul] at h2
      rw [map_add, map_sub]
      linear_combination (norm := abel) h2 - h3
    · rw [map_sub, hjγ, ← hb]
      simp only [map_add, map_sub, hφ, hcφ]
      abel
  obtain ⟨d, hd, y₁, hy₁⟩ := deca (φ (-b₀) - (-b₀)) (fun g hg => by
    have h1 := hcφ g
    rw [hb₀ g hg, map_sub, hφ] at h1
    simp only [map_sub, map_neg]
    linear_combination (norm := abel) -h1)
  have hb₁ : φ (-b₀ - d) - (-b₀ - d) = j y₁ := by
    rw [hy₁, map_sub]; abel
  have h₁ : ∀ g, r g = 1 → c g + (a g (-b₀ - d) - (-b₀ - d)) = 0 := by
    intro g hg
    rw [hb₀ g hg, map_sub, map_neg, hd g hg]; abel
  generalize -b₀ - d = b₁ at hb₁ h₁
  obtain ⟨k1, k2⟩ := key b₁ y₁ hb₁ h₁
  choose e he using k2
  choose! s hs using hl
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  set m : D := u • ∑ δ ∈ Δ, e (s δ) with hm
  have hcoc : ∀ g h, j (e (g * h)) = j (e g) + a g (j (e h)) := by
    intro g h
    rw [he, he, he, hc, hmul, map_add, map_sub]; abel
  have hav : ∀ g, r g ∈ Δ → a g (j m) - j m = -j (e g) := by
    intro g hg
    have h1 : ∑ δ ∈ Δ, j (e (g * s δ)) = ∑ δ ∈ Δ, j (e (s δ)) := by
      refine Finset.sum_nbij' (fun δ => r g * δ) (fun δ => (r g)⁻¹ * δ) ?_ ?_ ?_ ?_ ?_
      · intro δ hδ; exact hΔm _ hg _ hδ
      · intro δ hδ; exact hΔm _ (hΔi _ hg) _ hδ
      · intro δ _; simp
      · intro δ _; simp
      · intro δ hδ
        rw [he, he]
        exact k1 _ _ (by rw [map_mul, hs δ hδ, hs _ (hΔm _ hg _ hδ)])
    simp only [hcoc, Finset.sum_add_distrib, Finset.sum_const] at h1
    rw [hm, map_smul, map_smul, map_sum, map_sum, ← smul_sub,
      show ∑ δ ∈ Δ, a g (j (e (s δ))) - ∑ δ ∈ Δ, j (e (s δ)) = -(Δ.card • j (e g)) by
        rw [← h1]; abel,
      smul_neg, ← Nat.cast_smul_eq_nsmul O, smul_smul, hu, one_smul]
  have hz : ∀ g, r g ∈ Δ → c g + (a g (b₁ + j m) - (b₁ + j m)) = 0 := by
    intro g hg
    have h1 := hav g hg
    rw [he] at h1
    rw [map_add]
    linear_combination (norm := abel) h1
  have hb₂ : φ (b₁ + j m) - (b₁ + j m) = j (y₁ + (φD m - m)) := by
    rw [map_add, map_add, map_sub, hjφ, ← hb₁]; abel
  have hker : ∀ g, r g = 1 → c g + (a g (b₁ + j m) - (b₁ + j m)) = 0 := by
    intro g hg
    have h1 := hjγ g m
    have h2 := hjγ 1 m
    have h3 : a g (j m) = a 1 (j m) := by rw [← h1, ← h2, hg, map_one]
    by_cases hne : Δ.Nonempty
    · obtain ⟨δ, hδ⟩ := hne
      exact hz g (by rw [hg, ← mul_inv_cancel δ]; exact hΔm _ hδ _ (hΔi _ hδ))
    · have h4 : m = 0 := by rw [hm, Finset.not_nonempty_iff_eq_empty.1 hne]; simp
      rw [h4, map_zero, add_zero]; exact h₁ g hg
  generalize b₁ + j m = b at hz hb₂ hker
  generalize y₁ + (φD m - m) = y at hb₂
  obtain ⟨k3, k4⟩ := key b y hb₂ hker
  obtain ⟨g₀, hg₀⟩ := hγ
  obtain ⟨z, hzz⟩ := k4 g₀
  refine ⟨y, z, b, hb₂, hj ?_, fun δ hδ => ⟨hj ?_, hj ?_⟩, fun g hg => ?_, fun g hg => ?_⟩
  · rw [map_sub, map_sub, ← hg₀, hjγ, hjφ, hzz, ← hb₂]
    simp only [map_add, map_sub, hφ, hcφ]
    abel
  · have h1 := hz (s δ) (by rw [hs δ hδ]; exact hδ)
    have h2 := congrArg φ h1
    rw [← hs δ hδ, hjγ, ← hb₂]
    simp only [map_add, map_sub, hφ, hcφ, map_zero] at h2 ⊢
    linear_combination (norm := abel) h2 - h1
  · have h1 := hz (s δ) (by rw [hs δ hδ]; exact hδ)
    have h2 := congrArg (a g₀) h1
    have h3 := k3 (s δ * g₀) (g₀ * s δ) (by rw [map_mul, map_mul, mul_comm])
    rw [hc, hc, hmul, hmul] at h3
    rw [← hs δ hδ, hjγ, hzz]
    simp only [map_add, map_sub, map_zero] at h2 ⊢
    linear_combination (norm := abel) h3 + h2 - h1
  · linear_combination (norm := abel) hz g hg
  · rw [hzz, ← k3 g g₀ (by rw [hg, hg₀])]; abel
end GlobalTheory.HerrClass

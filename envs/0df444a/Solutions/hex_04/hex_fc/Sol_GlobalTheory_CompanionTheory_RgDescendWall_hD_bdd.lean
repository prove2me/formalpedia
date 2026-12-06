-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDescendWall.hD_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:27.361965+00:00
-- url     : https://prove2.me/submissions/f0322a16-0a3a-4bf7-b7d4-b789fc51db90

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_5d.hex_54.Thm_GlobalTheory_CompanionTheory_RgDescendWall_pk_spec
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_CompanionTheory_RgTransfer_cj_apply
import Theorems.hex_b1.hex_e7.Thm_GlobalTheory_CompanionTheory_RgTransfer_ht_left
import Theorems.hex_21.hex_b0.Thm_GlobalTheory_CompanionTheory_RgTransfer_leftGood_comp
import Theorems.hex_2a.hex_4a.Thm_GlobalTheory_CompanionTheory_RgTransfer_sec_left
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_b7.hex_cc.Thm_GlobalTheory_ThK_Dbl_An_BC_mul
import Theorems.hex_87.hex_bf.Thm_GlobalTheory_ThK_Dbl_An_Reg_mul
import Theorems.hex_db.hex_fd.Thm_GlobalTheory_ThK_Dbl_An_unfold
import Theorems.hex_ce.hex_91.Thm_GlobalTheory_ThK_Dbl_IsPar_inv
import Theorems.hex_6e.hex_89.Thm_GlobalTheory_ThK_Dbl_IsPar_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory.CompanionTheory.RgTransfer (cj cj_apply leftGood_comp sec_left Law ht_left)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDescendWall
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G₁ : Type} [Group G₁] [TopologicalSpace G₁]
variable {Γ K P : Subgroup G} {Γ₁ K₁ : Subgroup G₁} {j : G₁ →* G} {c : G → ℂ}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
namespace GlobalTheory.CompanionTheory.RgDescendWall
theorem _root_.solution [IsTopologicalGroup G] [LocallyCompactSpace G] {T : Type} (hK : IsCompact (K : Set G))
    (hcl : IsClosed (P : Set G)) (hi : Iwa P K) {ρ : K →* (W →L[ℂ] W)} (hρ : Continuous ρ)
    {s : P → G₁} (hsc : Continuous s) (S : Set T) (F : T → G₁ → A →L[ℂ] W)
    (hb : ∀ x, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ t ∈ S, ∀ y ∈ U, ‖F t y‖ ≤ M) (g : G) :
    ∃ U ∈ 𝓝 g, ∃ M : ℝ, ∀ t ∈ S, ∀ g' ∈ U, ‖hD hi ρ s (F t) g'‖ ≤ M := by
  obtain ⟨C, hC, hCg⟩ := exists_compact_mem_nhds g
  refine ⟨C, hCg, ?_⟩
  set C₁ : Set G := (fun a : G × G => a.1 * a.2⁻¹) '' (C ×ˢ (K : Set G)) with hC₁
  have hC₁c : IsCompact C₁ :=
    (hC.prod hK).image (continuous_fst.mul continuous_snd.inv)
  have hCq : IsCompact ((↑) ⁻¹' C₁ : Set P) :=
    hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hC₁c
  have hC' : IsCompact (s '' ((↑) ⁻¹' C₁ : Set P)) := hCq.image hsc
  have hM : ∃ M : ℝ, ∀ t ∈ S, ∀ x ∈ s '' ((↑) ⁻¹' C₁ : Set P), ‖F t x‖ ≤ M := by
    refine hC'.induction_on (p := fun u => ∃ M : ℝ, ∀ t ∈ S, ∀ x ∈ u, ‖F t x‖ ≤ M) ?_ ?_ ?_ ?_
    · exact ⟨0, fun _ _ _ h => absurd h (Set.notMem_empty _)⟩
    · rintro a b hab ⟨M, hM⟩
      exact ⟨M, fun t ht x hx => hM t ht x (hab hx)⟩
    · rintro a b ⟨M, hM⟩ ⟨N, hN⟩
      refine ⟨max M N, fun t ht x hx => ?_⟩
      rcases hx with hx | hx
      · exact (hM t ht x hx).trans (le_max_left _ _)
      · exact (hN t ht x hx).trans (le_max_right _ _)
    · intro x _
      obtain ⟨U, hU, M, hM⟩ := hb x
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, M, hM⟩
  obtain ⟨M, hM⟩ := hM
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
  refine ⟨B * M, fun t ht g' hg' => ?_⟩
  have hq : (pOf hi g' : G) ∈ C₁ := by
    refine ⟨(g', kOf hi g'), ⟨hg', (kOf hi g').2⟩, ?_⟩
    exact mul_inv_eq_of_eq_mul (pk_spec hi g')
  have h2 := hM t ht (s (pOf hi g')) ⟨_, hq, rfl⟩
  have h1 := hB (kOf hi g')⁻¹ (Set.mem_univ _)
  unfold hD
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
end GlobalTheory.CompanionTheory.RgDescendWall

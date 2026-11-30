-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.isotypic_submodules_span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:15:28.52641+00:00
-- url     : https://prove2.me/submissions/566b2d0b-ff47-42c8-ad83-e29bf76e8f87

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Theorems.hex_c3.hex_d3.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_vector_mem_isotypic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_95.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSp_iff_diagonal_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_fe.hex_7c.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_projections_exist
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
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


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
section
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
end
private theorem E_apply_mem_weightSp_add_rootW_of_isGLRep {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (hE : IsGLRep E) (mu : Fin n → ℤ) (x : V) (hx : x ∈ weightSp E mu) (a b : Fin n) :
    E a b x ∈ weightSp E (mu + rootW a b) := by
  rw [mem_weightSp_iff_diagonal_apply] at hx ⊢
  intro c
  have h1 := congrArg (fun F : Module.End K V => F x) (hE.1 c c a b)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, hx c, map_smul] at h1
  rw [sub_eq_iff_eq_add] at h1
  rw [h1]
  simp only [rootW, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  rcases eq_or_ne c a with rfl | hca <;> rcases eq_or_ne c b with rfl | hcb
  · simp
  · simp [hcb, hcb.symm, add_smul]
    abel
  · simp [hca, add_smul]
    abel
  · simp [hca, hcb, hcb.symm]
private theorem E_apply_mem_isoSub_of_mem {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (mu : Fin n → ℤ) (a b : Fin n) : ∀ x ∈ isoSub E mu, E a b x ∈ isoSub E mu := by
  intro x hx
  have hle : isoSub E mu ≤ (isoSub E mu).comap (E a b) := by
    unfold isoSub
    rw [Submodule.span_le]
    rintro y ⟨u, hu, v, hv, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    exact Submodule.subset_span ⟨E a b * u, mul_mem (Submonoid.subset_closure ⟨(a, b), rfl⟩) hu, v, hv, rfl⟩
  exact hle hx
end Formalism.MainNotions.G.GLWeightTheory
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) : IsotypicSubmodulesSpanTop := by
  classical
  intro n K V _ _ _ _ _ E hE
  set S : Submodule K V := ⨆ mu, isoSub E mu with hSdef
  have hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S := by
    intro a b x hx
    refine Submodule.iSup_induction (fun mu => isoSub E mu) (motive := fun x => E a b x ∈ S) hx ?_ ?_ ?_
    · intro mu y hy
      exact (le_iSup (fun mu => isoSub E mu) mu) (E_apply_mem_isoSub_of_mem E mu a b y hy)
    · rw [map_zero]
      exact S.zero_mem
    · intro y z hy hz
      rw [map_add]
      exact S.add_mem hy hz
  obtain ⟨W', hc, hW'⟩ := h2 K V n E hE S hS
  have hW'bot : W' = ⊥ := by
    by_contra hne
    obtain ⟨s, π, hπ, hπW, hbot, hπwt, hsum⟩ := weight_projections_exist E hE
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let T : Finset (Fin n → ℤ) := s.filter (fun mu => ∃ y ∈ W', y ≠ 0 ∧ y ∈ weightSp E mu)
    have hT : T.Nonempty := by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty] at hTe
      apply hw0
      rw [← hsum w]
      apply Finset.sum_eq_zero
      intro mu hmu
      by_contra hne0
      have hmT : mu ∈ T := Finset.mem_filter.mpr
        ⟨hmu, π mu w, hπW mu W' (fun a y hy => hW' a a y hy) w hwW, hne0, hπwt mu w⟩
      rw [hTe] at hmT
      exact Finset.notMem_empty _ hmT
    obtain ⟨mu, hmuT, hmin⟩ := T.exists_min_image (fun nu => ∑ i : Fin n, (i.val : ℤ) * nu i) hT
    obtain ⟨hmus, v, hvW, hv0, hvw⟩ := Finset.mem_filter.mp hmuT
    have hhw : IsHWV E mu v := by
      refine ⟨hv0, hvw, fun a b hab => ?_⟩
      by_contra hne1
      have hmem : E a b v ∈ weightSp E (mu + rootW a b) := E_apply_mem_weightSp_add_rootW_of_isGLRep E hE mu v hvw a b
      have hs' : mu + rootW a b ∈ s := by
        by_contra hns
        rw [hbot _ hns] at hmem
        exact hne1 ((Submodule.mem_bot K).mp hmem)
      have hT' : mu + rootW a b ∈ T := Finset.mem_filter.mpr ⟨hs', E a b v, hW' a b v hvW, hne1, hmem⟩
      have hle := hmin _ hT'
      have hcalc : ∑ i : Fin n, (i.val : ℤ) * (mu + rootW a b) i =
          (∑ i : Fin n, (i.val : ℤ) * mu i) + ((a.val : ℤ) - b.val) := by
        simp [rootW, Pi.single_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hab' : (a.val : ℤ) < b.val := by exact_mod_cast hab
      rw [hcalc] at hle
      linarith
    have hvS : v ∈ S := (le_iSup (fun mu => isoSub E mu) mu) (highest_vector_mem_isotypic E mu v hhw)
    have hvI : v ∈ S ⊓ W' := ⟨hvS, hvW⟩
    rw [hc.inf_eq_bot] at hvI
    exact hv0 ((Submodule.mem_bot K).mp hvI)
  rw [← hc.sup_eq_top, hW'bot, sup_bot_eq]
end Formalism.MainNotions.G.GLWeightTheory

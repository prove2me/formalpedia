-- Prove2me | solution 1 for GlobalTheory.NL.GradedLat.graded_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:38:42.077482+00:00
-- url     : https://prove2.me/submissions/dcff1da8-aec4-438e-b828-cab77f8e5882

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SingleMemOfSupportSubset
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e9.hex_f0.Thm_GlobalTheory_Per_single_mem_of_support_subset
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GradedLat
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
namespace GlobalTheory.NL.GradedLat
theorem _root_.solution (u : L) (D : Submodule L M) (Λ : Submodule L (ℤ → M)) (hu : u ≠ 0)
    (hr : ∀ k : ℤ, k ≠ 0 → u ^ k ≠ 1) (hF : Full D Λ)
    (hc : ∀ f ∈ Λ, (∀ k, f k ∈ D) ∧ ∃ m : ℤ, ∀ k < m, f k = 0)
    (hγ : ∀ x ∈ Λ, (fun k => u ^ k • x k) ∈ Λ) : Graded Λ := by
  classical
  obtain ⟨m, hm⟩ := hF
  have hval : ∀ (x : ℤ → M) (a : ℤ) k, (∑ i ∈ Finset.Ico a m, (Pi.single i (x i) : ℤ → M)) k
      = if k ∈ Finset.Ico a m then x k else 0 := by
    intro x a k
    simp only [Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_ite_eq]
  have tail : ∀ (x : ℤ → M) (a : ℤ), (∀ k, x k ∈ D) → (∀ k < a, x k = 0) →
      x - ∑ i ∈ Finset.Ico a m, (Pi.single i (x i) : ℤ → M) ∈ Λ := by
    intro x a hD hx
    apply hm
    · intro k
      rw [Pi.sub_apply, hval]
      split_ifs
      · simp
      · simpa using hD k
    · intro k hk
      rw [Pi.sub_apply, hval]
      by_cases h : k < a
      · simp [hx k h]
      · have : k ∈ Finset.Ico a m := Finset.mem_Ico.mpr ⟨not_lt.mp h, hk⟩
        simp [this]
  intro x
  constructor
  · intro hx
    obtain ⟨hD, a, ha⟩ := hc x hx
    refine ⟨⟨a, ha⟩, fun k => ?_⟩
    have h1 : ∑ i ∈ Finset.Ico a m, (Pi.single i (x i) : ℤ → M) ∈ Λ := by
      have := Λ.sub_mem hx (tail x a hD ha)
      simpa using this
    have h2 := GlobalTheory.Per.single_mem_of_support_subset u Λ hu hr hγ (Finset.Ico a m) _ h1
      (fun k hk => by rw [hval, if_neg hk]) k
    by_cases hk : k ∈ Finset.Ico a (m : ℤ)
    · rwa [hval, if_pos hk] at h2
    · by_cases hk' : k < a
      · rw [ha k hk']; simp
      · apply hm
        · intro j
          by_cases hjk : j = k
          · subst hjk; simpa using hD j
          · simp [Pi.single_eq_of_ne hjk]
        · intro i hi
          have : i ≠ k := by
            rintro rfl
            exact hk (Finset.mem_Ico.mpr ⟨not_lt.mp hk', hi⟩)
          simp [this]
  · rintro ⟨⟨a, ha⟩, h2⟩
    have hD : ∀ k, x k ∈ D := fun k => by simpa using (hc _ (h2 k)).1 k
    have := Λ.add_mem (tail x a hD ha) (Λ.sum_mem (t := Finset.Ico a m) fun i _ => h2 i)
    simpa using this
end GlobalTheory.NL.GradedLat

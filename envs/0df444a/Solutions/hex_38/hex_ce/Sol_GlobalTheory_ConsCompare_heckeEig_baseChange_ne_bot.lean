-- Prove2me | solution 1 for GlobalTheory.ConsCompare.heckeEig_baseChange_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:03:37.419132+00:00
-- url     : https://prove2.me/submissions/0caca9f2-aeeb-43c4-b919-6f642f30f2be

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CharPolyRootsConstruction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_ca.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AutCongrContinuousCycInertia
import Theorems.hex_49.hex_eb.Thm_GlobalTheory_ConsCompare_one_tmul_injective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConsCompare
namespace GlobalTheory.ConsCompare
theorem _root_.solution : ∀ (O B X M : Type) [CommRing O] [IsDomain O] [CommRing B] [IsDomain B] [Algebra O B] [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M] (T : Subalgebra O (X → O)) (T₁ : Subalgebra B (X → B)) (act : T →ₐ[O] Module.End O M) (act₁ : T₁ →ₐ[B] Module.End B (B ⊗[O] M)), Function.Injective (algebraMap O B) → Subalgebra.toSubmodule T₁ = Submodule.span B ((fun (f : X → O) (x : X) => algebraMap O B (f x)) '' (T : Set (X → O))) → (∀ (f : T) (f₁ : T₁), (∀ x, (f₁ : X → B) x = algebraMap O B ((f : X → O) x)) → act₁ f₁ = (act f).baseChange B) → ∀ x : X, heckeEig T act x ≠ ⊥ → heckeEig T₁ act₁ x ≠ ⊥ := by
  intro O B X M _ _ _ _ _ _ _ _ _ T T₁ act act₁ hinj hs hac x hx
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj (nonZeroDivisors O) (TensorProduct.mk O (FractionRing O) M 1) v
  have hs0 : algebraMap O (FractionRing O) (s : O) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
  have hms' : algebraMap O (FractionRing O) (s : O) • v = TensorProduct.mk O (FractionRing O) M 1 m := by
    rw [algebraMap_smul]
    exact hms
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [map_zero] at hms'
    exact hv0 ((smul_eq_zero.1 hms').resolve_left hs0)
  have hm : ∀ f : T, act f m = (f : X → O) x • m := fun f => by
    have h1 := (Submodule.mem_iInf _).1 (hms' ▸ Submodule.smul_mem _ _ hv) f
    rw [Module.End.mem_eigenspace_iff, algebraMap_smul] at h1
    apply one_tmul_injective O (FractionRing O) M (IsFractionRing.injective O _)
    rw [map_smul, ← h1]
    rfl
  have h1 : ∀ g (hg : g ∈ Submodule.span B ((fun (f : X → O) (x : X) => algebraMap O B (f x)) ''
      (T : Set (X → O)))) (hg' : g ∈ T₁), act₁ ⟨g, hg'⟩ (1 ⊗ₜ m) = g x • (1 ⊗ₜ m) := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨f, hf, rfl⟩ := hg
      intro hg'
      rw [hac ⟨f, hf⟩ _ fun _ => rfl, LinearMap.baseChange_tmul, hm, tmul_smul, algebraMap_smul]
    | zero =>
      intro hg'
      have : (⟨0, hg'⟩ : T₁) = 0 := rfl
      simp [this]
    | add f g hf hg ihf ihg =>
      intro hg'
      rw [← hs] at hf hg
      have : (⟨f + g, hg'⟩ : T₁) = ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
      rw [this, map_add, LinearMap.add_apply, ihf, ihg, Pi.add_apply, add_smul]
    | smul b f hf ih =>
      intro hg'
      rw [← hs] at hf
      have : (⟨b • f, hg'⟩ : T₁) = b • ⟨f, hf⟩ := rfl
      rw [this, map_smul, LinearMap.smul_apply, ih, Pi.smul_apply, smul_assoc]
  refine (Submodule.ne_bot_iff _).2 ⟨1 ⊗ₜ (1 ⊗ₜ m), (Submodule.mem_iInf _).2 fun f => ?_, fun h => hm0 ?_⟩
  · rw [Module.End.mem_eigenspace_iff, LinearMap.baseChange_tmul, h1 f.1 (hs ▸ f.2) f.2, tmul_smul,
      algebraMap_smul]
  · apply one_tmul_injective O B M hinj
    apply one_tmul_injective B (FractionRing B) _ (IsFractionRing.injective B _)
    simpa using h
end GlobalTheory.ConsCompare

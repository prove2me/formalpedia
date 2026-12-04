-- Prove2me | solution 1 for GlobalTheory.AdaptedExists.exists_factor_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:44:34.650154+00:00
-- url     : https://prove2.me/submissions/901434f7-0d08-45a3-869c-e5e1149a4034

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
import Theorems.hex_fa.hex_8e.Thm_GlobalTheory_AdaptedExists_form_mulVec
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_AdaptedExists_exists_smul_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists
namespace GlobalTheory.AdaptedExists
theorem _root_.solution : ∀ (E E₀ : Type) [Field E] [NumberField E] [StarRing E] [Field E₀] [NumberField E₀] [StarRing E₀] (e : E₀ ≃+* E), (∀ y, e (star y) = star (e y)) → ∀ (n m : ℕ) (J : Matrix (Fin n) (Fin n) E) (B : Matrix (Fin n) (Fin m) E) (G : Matrix (Fin m) (Fin m) E₀) (Λ : Submodule (𝓞 E) (Fin n → E)), Jᴴ = J → Bᴴ * J * B = G.map e → G.det ≠ 0 → Submodule.IsLattice E Λ → (∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, star y ⬝ᵥ (J *ᵥ x) ∈ (algebraMap (𝓞 E) E).range) → (∀ z ∈ Λ, ∃ y : Fin m → E, B *ᵥ y ∈ Λ ∧ (Bᴴ * J) *ᵥ (z - B *ᵥ y) = 0) → ∃ L : Submodule (𝓞 E₀) (Fin m → E₀), Submodule.IsLattice E₀ L ∧ (∀ y, y ∈ L ↔ (B *ᵥ fun l => e (y l)) ∈ Λ) ∧ ∀ x, x ∈ L ↔ ∀ y ∈ L, star y ⬝ᵥ (G *ᵥ x) ∈ (algebraMap (𝓞 E₀) E₀).range := by
  intro E E₀ _ _ _ _ _ _ e he n m J B G Λ hJ hG hd hΛ hdual hproj
  let f : (Fin m → E₀) →ₗ[ℤ] (Fin n → E) :=
    { toFun := fun y => B *ᵥ fun l => e (y l)
      map_add' := fun x y => by rw [← mulVec_add]; congr 1; ext l; simp
      map_smul' := fun c x => by rw [RingHom.id_apply, ← mulVec_smul]; congr 1; ext l; simp }
  have hsm : ∀ (c : 𝓞 E₀) y, f (c • y) = RingOfIntegers.mapRingEquiv e c • f y := fun c y => by
    change B *ᵥ _ = (e c) • (B *ᵥ _)
    rw [← mulVec_smul]; congr 1; ext l
    exact map_mul e _ _
  have hform : ∀ x y, star (f x) ⬝ᵥ (J *ᵥ f y) = e (star x ⬝ᵥ (G *ᵥ y)) := fun x y => by
    change star (B *ᵥ _) ⬝ᵥ (J *ᵥ (B *ᵥ _)) = _
    rw [form_mulVec, hG]
    simp [dotProduct, mulVec, he]
  have hint : ∀ c, e c ∈ (algebraMap (𝓞 E) E).range ↔ c ∈ (algebraMap (𝓞 E₀) E₀).range := fun c =>
    ⟨fun ⟨b, hb⟩ => ⟨RingOfIntegers.mapRingEquiv e.symm b, e.injective ((e.apply_symm_apply _).trans hb)⟩,
      fun ⟨b, hb⟩ => ⟨RingOfIntegers.mapRingEquiv e b, hb ▸ rfl⟩⟩
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun y hy =>
    Matrix.eq_zero_of_mulVec_eq_zero hd (funext fun s => by
      have := hform (Pi.single s 1) y
      rw [hy] at this
      simpa [Pi.star_single] using this.symm)
  let L : Submodule (𝓞 E₀) (Fin m → E₀) :=
    { carrier := {y | f y ∈ Λ}
      add_mem' := fun hx hy => by simpa using add_mem hx hy
      zero_mem' := by simp
      smul_mem' := fun c y hy => by
        change f (c • y) ∈ Λ
        rw [hsm]; exact Λ.smul_mem _ hy }
  refine ⟨L, ⟨?_, ?_⟩, fun y => Iff.rfl, fun x => ⟨fun hx y hy => ?_, fun hx => ?_⟩⟩
  · have h1 : (Λ.restrictScalars ℤ).FG := hΛ.fg.restrictScalars
    refine Submodule.FG.of_restrictScalars ℤ (Submodule.fg_of_fg_map_injective f hf (h1.of_le ?_))
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨c, hc, h⟩ := exists_smul_mem (L := Λ) (x := f y) (hΛ.span_eq_top ▸ Submodule.mem_top)
    obtain ⟨c, rfl⟩ := (RingOfIntegers.mapRingEquiv e).surjective c
    have hc' : (c : E₀) ≠ 0 := by simpa using hc
    rw [← Submodule.smul_mem_iff _ hc']
    exact Submodule.subset_span (show f (c • y) ∈ Λ from hsm c y ▸ h)
  · rw [← hint, ← hform]
    exact (hdual _).1 hx _ hy
  · refine (hdual (f x)).2 fun z hz => ?_
    obtain ⟨y, hy, h0⟩ := hproj z hz
    have hy' : f (fun l => e.symm (y l)) = B *ᵥ y := by
      change B *ᵥ _ = _
      simp
    have h1 : star (z - B *ᵥ y) ⬝ᵥ (J *ᵥ f x) = 0 := by
      change star _ ⬝ᵥ (J *ᵥ (B *ᵥ _)) = 0
      have : star (z - B *ᵥ y) ᵥ* (J * B) = 0 := by
        have := congrArg star h0
        rwa [star_mulVec, conjTranspose_mul, hJ, conjTranspose_conjTranspose, star_zero] at this
      rw [mulVec_mulVec, dotProduct_mulVec, this, zero_dotProduct]
    rw [star_sub, sub_dotProduct, sub_eq_zero] at h1
    rw [h1, ← hy', hform, hint]
    exact hx _ (show f _ ∈ Λ from hy' ▸ hy)
end GlobalTheory.AdaptedExists

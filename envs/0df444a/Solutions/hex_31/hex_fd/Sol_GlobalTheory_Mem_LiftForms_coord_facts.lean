-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.coord_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:48:05.612604+00:00
-- url     : https://prove2.me/submissions/e0b771f6-bb56-4aeb-95e4-e71bad1567ac

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Theorems.hex_4f.hex_e1.Thm_GlobalTheory_Mem_LiftForms_orth_inf_range
import Theorems.hex_0d.hex_08.Thm_GlobalTheory_Mem_LiftForms_inner_of_norm_sq
import Theorems.hex_0f.hex_b4.Thm_GlobalTheory_Mem_LiftForms_inj_of_norm_sq
import Theorems.hex_61.hex_e5.Thm_GlobalTheory_Mem_LiftForms_hform_orth
import Theorems.hex_99.hex_ca.Thm_GlobalTheory_Mem_LiftForms_range_lvlForm
import Theorems.hex_c2.hex_1a.Thm_GlobalTheory_Mem_LiftForms_csum_lvlForm
import Theorems.hex_34.hex_a5.Thm_GlobalTheory_Mem_LiftForms_lvlForm_lvlOp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_Mem_LiftForms_lE_mem
import Theorems.hex_44.hex_4e.Thm_GlobalTheory_Mem_LiftForms_lvlOp_lE
import Theorems.hex_28.hex_bf.Thm_GlobalTheory_Mem_LiftForms_lvlOp_mem
import Theorems.hex_a0.hex_5a.Thm_GlobalTheory_Mem_LiftForms_exists_lvl_proj
import Theorems.hex_92.hex_45.Thm_GlobalTheory_Mem_LiftForms_span_range_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_09.hex_b7.Thm_Formalism_L2_DIV_BlockDat_lf_l_proj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_58.Thm_GlobalTheory_Mem_inner_of_norm_sq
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
variable {σ : K →+* ℂ} {H M ML : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M] [AddCommGroup ML] [Module K ML]
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution (h : BlockHyp B ℓ v0 s) (hZ : ∀ g, ∀ f ∈ Z, B.r g f ∈ Z)
    (j : B.S.Forms →ₛₗ[σ] H) (hj : ∀ f g : B.S.Forms, inner ℂ (j f) (j g) = σ (B.S.csum f g))
    (Kθ : Submodule ℂ H) (hz1 : ∀ f ∈ Z, j f ∈ Kθᗮ) (hz2 : ∀ w, (∀ f ∈ Z, inner ℂ (j f) w = 0) → w ∈ Kθ)
    (eV : M →ₗ[ℂ] H) (hn : ∀ x, ‖eV x‖ ^ 2 = (Nat.card ℓ.P : ℝ) * ‖x‖ ^ 2)
    (hr : LinearMap.range eV = Submodule.span ℂ (j '' lvlForms B.S B.r ℓ.P ℓ.ψ))
    (eM : M →ₗ[ℂ] M) (hid : eM ∘ₗ eM = eM) (hsa : eM.IsSymmetric)
    (he : ∀ x f, eV x = j f → eV (eM x) = j (B.S.gaOp B.r (idemOf ℓ.X) f))
    (J : (Fin (B.S.lvlDim B.r ℓ.P ℓ.ψ) → K) →ₛₗ[σ] M) (hJ : ∀ x, eV (J x) = j (lvlForm B.S B.r ℓ.P ℓ.ψ x)) :
    (∀ x y, inner ℂ (J x) (J y) = σ (hform (B.S.lvlH B.r ℓ.P ℓ.ψ) x y)) ∧
    (∀ x, eM (J x) = J (B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X) *ᵥ x)) ∧
    (Kθ.comap eV)ᗮ ⊓ LinearMap.range eM = Submodule.span ℂ (Set.range fun k => J (B.lE ℓ Z *ᵥ Pi.single k 1)) ∧
    (∀ y, eM ((Kθ.comap eV)ᗮ.starProjection y) = ((Kθ.comap eV)ᗮ ⊓ LinearMap.range eM).starProjection y) ∧
    ∀ x, ((Kθ.comap eV)ᗮ ⊓ LinearMap.range eM).starProjection (J x) = J (B.lE ℓ Z *ᵥ (B.lPr ℓ Z *ᵥ x)) := by
  have hpos : (0 : ℝ) < Nat.card ℓ.P := by exact_mod_cast Nat.card_pos (α := ℓ.P)
  have hc : (((Nat.card ℓ.P : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hin := inner_of_norm_sq eV hpos hn
  have hinj := inj_of_norm_sq eV hpos hn
  have h1 : ∀ x y, inner ℂ (J x) (J y) = σ (hform (B.S.lvlH B.r ℓ.P ℓ.ψ) x y) := by
    intro x y
    apply mul_left_cancel₀ hc
    rw [← hin, hJ, hJ, hj, csum_lvlForm, map_mul, map_natCast]
    simp
  have h2 : ∀ x, eM (J x) = J (B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X) *ᵥ x) := by
    intro x
    apply hinj
    rw [he _ _ (hJ x), hJ, lvlForm_lvlOp h]
  obtain ⟨h3, h4⟩ := orth_inf_range (Kθ.comap eV) eM hid hsa J {x | lvlForm B.S B.r ℓ.P ℓ.ψ x ∈ Z}
    (Set.range fun z => B.lE ℓ Z *ᵥ z) _ h2
    (by
      intro x hx u hu
      apply mul_left_cancel₀ hc
      rw [← hin, hJ, mul_zero]
      exact hz1 _ hx _ hu)
    (by
      intro w hw
      refine hz2 _ fun f hf => ?_
      obtain ⟨x, hx, hxf⟩ := exists_lvl_proj h hZ hf
      have hw' : inner ℂ (j (lvlForm B.S B.r ℓ.P ℓ.ψ x)) (eV w) = 0 := by
        rw [← hJ, hin, hw x hx, mul_zero]
      have hmem : eV w ∈ Submodule.span ℂ (j '' lvlForms B.S B.r ℓ.P ℓ.ψ) := hr ▸ ⟨w, rfl⟩
      have hle : Submodule.span ℂ (j '' lvlForms B.S B.r ℓ.P ℓ.ψ) ≤
          (Submodule.span ℂ {j f - j (lvlForm B.S B.r ℓ.P ℓ.ψ x)})ᗮ := by
        rw [Submodule.span_le, ← range_lvlForm]
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hj, hj, hxf, sub_self]
      have := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hmem)
      rwa [inner_sub_left, hw', sub_zero] at this)
    (by
      intro x hx
      exact lvlOp_mem h hZ x hx)
    (by
      rintro _ ⟨z, rfl⟩
      exact lE_mem h z)
    (by
      rintro _ ⟨z, rfl⟩
      exact lvlOp_lE h z)
  refine ⟨h1, h2, h3.trans (span_range_mulVec J _), h4, fun x => ?_⟩
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [h3]
    exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩
  · intro w hw
    rw [h3] at hw
    have hle : Submodule.span ℂ (J '' Set.range fun z => B.lE ℓ Z *ᵥ z) ≤
        (Submodule.span ℂ {J x - J (B.lE ℓ Z *ᵥ (B.lPr ℓ Z *ᵥ x))})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, h1, h1,
        hform_orth (BlockDat.lf_l_proj h), sub_self]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hw)
end GlobalTheory.Mem.LiftForms

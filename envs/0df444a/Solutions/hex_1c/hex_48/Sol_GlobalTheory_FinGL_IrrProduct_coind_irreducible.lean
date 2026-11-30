-- Prove2me | solution 1 for GlobalTheory.FinGL.IrrProduct.coind_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:27:45.431486+00:00
-- url     : https://prove2.me/submissions/4294785a-344c-4ba3-9389-bd800e7ad35c

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDiagActEq
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsSimpleModuleOfFinrankEnd
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveKernelCoindIntertwiningMapStatement
import Definitions.hex_f0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCoindIntertwinerOfDoubleCosetStatement
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCosetStatement
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalLeviDatumPermBlocksMatchStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfNeZeroMapIsotypicSumOfCopiesStatement
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGLHomConjPermMatrixOfBlocksMatchStatement
import Definitions.hex_c8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroIntertwiningOfCommutingIsotypicFactoStatement
import Definitions.hex_8c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermOfBlockSizeBijectionStatement
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviGeneratedCommutingBlockGLStatement
import Definitions.hex_2b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfIrr
import Theorems.hex_39.hex_92.Thm_GlobalTheory_FinGL_IrrProduct_nontrivial_of_irr
import Theorems.hex_14.hex_11.Thm_GlobalTheory_FinGL_IrrProduct_finiteDimensional_of_irr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_09.hex_06.Thm_GlobalTheory_CuspCharCompare_isSimpleModule_of_finrank_end
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ef.hex_e2.Thm_GlobalTheory_T_exists_injective_kernel_coind_intertwiningMap
import Theorems.hex_b1.hex_2f.Thm_GlobalTheory_T_exists_ne_zero_coindIntertwiner_of_doubleCoset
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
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
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.IrrProduct
variable {G V V' W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.FinGL.IrrProduct
theorem _root_.solution [Finite G] (P : Subgroup G) (σ : Representation ℂ P V) (hσ : σ.IsIrreducible)
    (h : ∀ K : G → V →ₗ[ℂ] V, (∀ (p' : P) (g : G) (p : P), K ((p' : G) * g * (p : G)) = σ p' ∘ₗ K g ∘ₗ σ p) →
      ∀ g, K g ≠ 0 → g ∈ P) : (Representation.coind P.subtype σ).IsIrreducible := by
  have := nontrivial_of_irr hσ
  have := finiteDimensional_of_irr hσ
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨K, hi, hK⟩ := GlobalTheory.T.exists_injective_kernel_coind_intertwiningMap G P P V V σ σ
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.T.exists_ne_zero_coindIntertwiner_of_doubleCoset G P P V V σ σ 1 LinearMap.id (fun e => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (LinearMap.congr_fun e v)) (fun p p' e => by
      have : p' = p := Subtype.ext (by simpa using e)
      rw [this]; rfl)
  have hl : ∀ Ψ (p : P), K Ψ p = σ p ∘ₗ K Ψ 1 := fun Ψ p => by
    have := hK Ψ p 1 1
    simpa [Module.End.one_eq_id] using this
  have hr : ∀ Ψ (p : P), K Ψ p = K Ψ 1 ∘ₗ σ p := fun Ψ p => by
    have := hK Ψ 1 1 p
    simpa [Module.End.one_eq_id] using this
  let E : Representation.IntertwiningMap (Representation.coind P.subtype σ) (Representation.coind P.subtype σ) →ₗ[ℂ]
      Representation.IntertwiningMap σ σ :=
    { toFun := fun Ψ => ⟨K Ψ 1, fun p => (hr Ψ p).symm.trans (hl Ψ p)⟩
      map_add' := fun a b => Representation.IntertwiningMap.ext (by simp)
      map_smul' := fun a b => Representation.IntertwiningMap.ext (by simp) }
  have hE : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro Ψ h0
    have h1 : K Ψ 1 = 0 := congrArg Representation.IntertwiningMap.toLinearMap h0
    apply hi
    rw [map_zero]
    funext g
    by_contra hg
    apply hg
    have := hl Ψ ⟨g, h _ (hK Ψ) g hg⟩
    rw [h1] at this
    simpa using this
  have hf : Module.Finite ℂ (Representation.IntertwiningMap σ σ) :=
    Module.finite_of_finrank_eq_succ (Representation.IsIrreducible.finrank_intertwiningMap_self σ)
  have hf2 := Module.Finite.of_injective E hE
  have h1 := LinearMap.finrank_le_finrank_of_injective hE
  rw [Representation.IsIrreducible.finrank_intertwiningMap_self σ] at h1
  have : Nontrivial (Representation.IntertwiningMap (Representation.coind P.subtype σ)
    (Representation.coind P.subtype σ)) := ⟨⟨Φ, 0, hΦ⟩⟩
  have h2 := le_antisymm h1 Module.finrank_pos
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  refine GlobalTheory.CuspCharCompare.isSimpleModule_of_finrank_end ?_
  rw [← h2]
  exact (Representation.IntertwiningMap.equivAlgEnd
    (ρ := Representation.coind P.subtype σ)).toLinearEquiv.finrank_eq.symm
end GlobalTheory.FinGL.IrrProduct

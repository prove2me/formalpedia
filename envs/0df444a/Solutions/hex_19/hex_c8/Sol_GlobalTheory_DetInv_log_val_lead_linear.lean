-- Prove2me | solution 1 for GlobalTheory.DetInv.log_val_lead_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:37:43.9908+00:00
-- url     : https://prove2.me/submissions/0004420e-82f9-430a-9d51-7ebf5a0a68da

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTensorExists
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_bf.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantEigenPropertyStatement
import Definitions.hex_f8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantElementProductStatement
import Definitions.hex_54.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionOnMonoidLinearStatement
import Definitions.hex_28.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantValuationBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_71.Thm_GlobalTheory_DetInv_theta_tensor_exists
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_T_additive_function_on_monoid_linear
import Theorems.hex_64.hex_74.Thm_GlobalTheory_T_determinant_element_product
import Theorems.hex_b6.hex_9d.Thm_GlobalTheory_T_psi_determinant_eigen_property
import Theorems.hex_08.hex_7a.Thm_GlobalTheory_card_ringHom_to_integers_eq_finrank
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
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (ψ : RL p O Λ →+* RL p O Λ), IsPsi ψ → ∀ τ : Λ →+* O, ∃ (κ₀ : ℝ) (κ : (Λ →+* O) → ℝ), ∀ (N : ℕ) (Δ : RL p O Λ) (a : (Λ →+* O) → ℕ) (c : (Λ →+* O) → C), IsDetElt ε ψ N Δ → HasOrders C ε N Δ a c → Real.log (v (c τ)) = N * κ₀ + ∑ᶠ σ, (a σ : ℝ) * κ σ := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ ψ hψ τ
  classical
  haveI : Finite (Λ →+* O) := (GlobalTheory.card_ringHom_to_integers_eq_finrank p C v O hv Λ).1
  letI : Fintype (Λ →+* O) := Fintype.ofFinite _
  let S : Set (Option (Λ →+* O) → ℕ) := {x | ∃ (Δ : RL p O Λ) (c : (Λ →+* O) → C),
    IsDetElt ε ψ (x none) Δ ∧ HasOrders C ε (x none) Δ (fun σ => x (some σ)) c}
  let F : (Option (Λ →+* O) → ℕ) → ℝ := fun x =>
    if h : x ∈ S then Real.log (v (Classical.choose (Classical.choose_spec h) τ)) else 0
  have hF : ∀ x (h : x ∈ S) (Δ : RL p O Λ) (c : (Λ →+* O) → C), IsDetElt ε ψ (x none) Δ →
      HasOrders C ε (x none) Δ (fun σ => x (some σ)) c → F x = Real.log (v (c τ)) := by
    intro x h Δ c h1 h2
    simp only [F, dif_pos h]
    obtain ⟨h1', h2'⟩ := Classical.choose_spec (Classical.choose_spec h)
    rw [GlobalTheory.T.psi_determinant_eigen_property p C v O hv ε hε Λ ψ hψ (x none) _ Δ _ _ c h1' h1 h2' h2 τ]
  obtain ⟨f, hf, -⟩ := theta_tensor_exists p C v O hv ε hε Λ τ
  have hne : ∀ N (Δ : RL p O Λ) a (c : (Λ →+* O) → C), HasOrders C ε N Δ a c →
      ((v (c τ) : NNReal) : ℝ) ≠ 0 := fun N Δ a c h =>
    NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff v).2 (h τ f hf).2.1)
  obtain ⟨κ', hκ'⟩ := GlobalTheory.T.additive_function_on_monoid_linear (Option (Λ →+* O)) S F (by
    rintro x ⟨Δ, c, h1, h2⟩ y ⟨Δ', c', h1', h2'⟩
    obtain ⟨k1, k2⟩ := GlobalTheory.T.determinant_element_product p O C ε Λ ψ _ _ Δ Δ' _ _ c c' h1 h1' h2 h2'
    have hxy : x + y ∈ S := ⟨Δ * Δ', c * c', k1, k2⟩
    refine ⟨hxy, ?_⟩
    rw [hF _ hxy _ _ k1 k2, hF x ⟨Δ, c, h1, h2⟩ _ _ h1 h2, hF y ⟨Δ', c', h1', h2'⟩ _ _ h1' h2',
      Pi.mul_apply, map_mul, NNReal.coe_mul, Real.log_mul (hne _ _ _ _ h2) (hne _ _ _ _ h2')])
  refine ⟨κ' none, fun σ => κ' (some σ), ?_⟩
  intro N Δ a c h1 h2
  let x : Option (Λ →+* O) → ℕ := fun o => o.elim N a
  have hx : x ∈ S := ⟨Δ, c, h1, h2⟩
  rw [← hF x hx Δ c h1 h2, hκ' x hx, Fintype.sum_option, finsum_eq_sum_of_fintype]
  rfl
end GlobalTheory.DetInv

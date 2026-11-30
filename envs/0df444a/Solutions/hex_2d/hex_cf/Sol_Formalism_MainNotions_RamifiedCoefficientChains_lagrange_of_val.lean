-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.lagrange_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:01.610459+00:00
-- url     : https://prove2.me/submissions/bfd0bc5c-f979-4eaf-b7ca-8a607bb06a62

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_4d.hex_a8.Thm_Formalism_MainNotions_RamifiedCoefficientChains_natCast_le_withTop
import Theorems.hex_72.hex_e7.Thm_Formalism_MainNotions_RamifiedCoefficientChains_assoc_of_v
import Theorems.hex_c4.hex_e5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_v_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_6b.Thm_Formalism_ZetaNonvanishing_LIFTV_lagrangeIdealSg_proof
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (p : ℕ) [Fact p.Prime] [IsDomain O]
    (hinj : Function.Injective (algebraMap O LL)) (hvp : v (p : LL) = 1)
    (hO : ∀ x : LL, 0 ≤ v x → ∃ a : O, algebraMap O LL a = x)
    (S₁ S₂ : Finset ℤ) (sg : ℕ) (c : ℤ → O) (hd : Disjoint S₁ S₂)
    (hc : ∀ a ∈ S₁ ∪ S₂, ∀ b ∈ S₁ ∪ S₂, a ≠ b →
      v (algebraMap O LL (c a - c b)) = ((sg + padicValInt p (a - b) : ℕ) : WithTop ℚ))
    (E : ℕ) (hE : ∀ a ∈ S₁,
      v (algebraMap O LL ((∏ b ∈ S₂, (Polynomial.X - Polynomial.C (c b))).eval (c a))) +
        v (algebraMap O LL ((Polynomial.derivative
          (∏ b ∈ S₁, (Polynomial.X - Polynomial.C (c b)))).eval (c a))) ≤ (E : WithTop ℚ)) :
    Polynomial.C (((p : ℕ) : O) ^ E) ∈
        Ideal.span ({∏ b ∈ S₁, (Polynomial.X - Polynomial.C (c b)),
          ∏ b ∈ S₂, (Polynomial.X - Polynomial.C (c b))} : Set (Polynomial O)) := by
  classical
  have hL := Formalism.ZetaNonvanishing.LIFTV.lagrangeIdealSg_proof p O sg S₁ S₂ c hd (fun a ha b hb hab =>
    assoc_of_v v hinj hvp hO _ _ (hc a (Finset.mem_union_left _ ha) b hb hab))
  set Em : ℕ := S₁.sup fun a =>
        (∑ b ∈ S₂, (sg + padicValInt p (a - b))) + ∑ a' ∈ S₁.erase a, (sg + padicValInt p (a - a'))
    with hEm
  have hle : Em ≤ E := by
    refine Finset.sup_le fun a ha => ?_
    have h1 : (∏ b ∈ S₂, (Polynomial.X - Polynomial.C (c b))).eval (c a) =
        ∏ b ∈ S₂, (c a - c b) := by
      rw [Polynomial.eval_prod]; simp
    have h2 : (Polynomial.derivative (∏ b ∈ S₁, (Polynomial.X - Polynomial.C (c b)))).eval (c a) =
        ∏ b ∈ S₁.erase a, (c a - c b) := by
      have := Lagrange.eval_nodal_derivative_eval_node_eq (s := S₁) (v := c) ha
      rw [Lagrange.nodal, Lagrange.nodal] at this
      rw [this, Polynomial.eval_prod]; simp
    have h3 := hE a ha
    rw [h1, h2, v_prod v S₂ (fun b => c a - c b) (fun b => sg + padicValInt p (a - b))
      (fun b hb => hc a (Finset.mem_union_left _ ha) b (Finset.mem_union_right _ hb)
        (fun hab => (Finset.disjoint_left.1 hd ha) (hab ▸ hb))),
      v_prod v (S₁.erase a) (fun b => c a - c b) (fun b => sg + padicValInt p (a - b))
      (fun b hb => hc a (Finset.mem_union_left _ ha) b
        (Finset.mem_union_left _ (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm),
      ← Nat.cast_add] at h3
    exact natCast_le_withTop h3
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, mul_comm, Polynomial.C_mul]
  exact Ideal.mul_mem_left _ _ hL
end Formalism.MainNotions.RamifiedCoefficientChains

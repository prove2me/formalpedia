-- Prove2me | solution 1 for GlobalTheory.JointHarm.finrank_jointHW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:24:39.743488+00:00
-- url     : https://prove2.me/submissions/82b30aed-fc7a-4f50-8247-b3e34b37367c

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Theorems.hex_68.hex_e8.Thm_GlobalTheory_JointHarm_rv_inj
import Theorems.hex_b6.hex_71.Thm_GlobalTheory_JointHarm_ShapeData_unique
import Theorems.hex_c9.hex_6e.Thm_GlobalTheory_JointHarm_four_of_joint
import Theorems.hex_25.hex_5b.Thm_GlobalTheory_JointHarm_joint_of_four
import Theorems.hex_5a.hex_db.Thm_GlobalTheory_JointHarm_BlockHW_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_Harm_HighestUnique_eval_congr_vars
import Theorems.hex_d7.hex_e8.Thm_GlobalTheory_Harm_HighestUnique_eval_mul_prod_eq
import Theorems.hex_73.hex_92.Thm_GlobalTheory_JointHarm_Minor_minorPoly_highest
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_JointHarm_exists_eq_mul_minorPoly
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_8f.hex_ba.Thm_GlobalTheory_JointHarm_zA_inj
import Theorems.hex_6e.hex_25.Thm_GlobalTheory_JointHarm_zB_inj
import Theorems.hex_e3.hex_3d.Thm_GlobalTheory_JointHarm_zC_inj
import Theorems.hex_41.hex_0b.Thm_GlobalTheory_JointHarm_zD_inj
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.JointHarm.length_negList
attribute [local simp] GlobalTheory.JointHarm.length_posList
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
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution {μ : Ix p q → ℚ} {μ' : Ix r s → ℚ} {α β γ δ : ℕ → ℕ}
    (h : ShapeData μ μ' α β γ δ) : Module.finrank ℂ (jointHW μ μ') = 1 := by
  have hid : Function.Injective (id : Ln p q r s → Ln p q r s) := Function.injective_id
  have ⟨a1, b1, c1, d1, a2, b2, c2, d2, _⟩ := h
  rw [min_comm] at a2 b2 c2 d2
  have iA := zA_inj hid
  have iB := rv_inj (zB_inj hid)
  have iC := zC_inj hid
  have iD := rv_inj (zD_inj hid)
  obtain ⟨nA, vA, hA⟩ := Minor.minorPoly_highest _ _ _ (bA p q r s) iA α a1 a2
  obtain ⟨nB, vB, hB⟩ := Minor.minorPoly_highest _ _ _ (rv (bB p q r s)) iB β b1 b2
  obtain ⟨nC, vC, hC⟩ := Minor.minorPoly_highest _ _ _ (bC p q r s) iC γ c1 c2
  obtain ⟨nD, vD, hD⟩ := Minor.minorPoly_highest _ _ _ (rv (bD p q r s)) iD δ d1 d2
  let B : Fin 4 → Set (Ln p q r s) := ![Set.range (bA p q r s), Set.range (rv (bB p q r s)),
    Set.range (bC p q r s), Set.range (rv (bD p q r s))]
  let D : Fin 4 → Pol p q r s := ![minorPoly (bA p q r s) α, minorPoly (rv (bB p q r s)) β,
    minorPoly (bC p q r s) γ, minorPoly (rv (bD p q r s)) δ]
  have hB4 : ∀ i j, i ≠ j → ∀ v ∈ B i, v ∉ B j := by
    intro i j hij v
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (rintro ⟨u, rfl⟩ ⟨w, e⟩; simp [zA, zB, zC, zD, rv] at e)
  have hv4 : ∀ j, ∀ v ∈ (D j).vars, v ∈ B j := by
    intro j
    fin_cases j
    exacts [vA, vB, vC, vD]
  have hd : ∀ i, ∀ v ∈ B i, pderiv v (∏ j ∈ Finset.univ.erase i, D j) = 0 := by
    intro i v hv
    refine pderiv_eq_zero_of_notMem_vars fun h' => ?_
    obtain ⟨j, hj, h''⟩ := Finset.mem_biUnion.1 (vars_prod _ h')
    exact hB4 i j (Finset.ne_of_mem_erase hj).symm v hv (hv4 j v h'')
  have hm := fun i => Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)
  have hΦ : FourHW α β γ δ (∏ j, D j) :=
    ⟨hm 0 ▸ hA.mul fun w => hd 0 _ ⟨w, rfl⟩, hm 1 ▸ hB.mul fun w => hd 1 _ ⟨w, rfl⟩,
      hm 2 ▸ hC.mul fun w => hd 2 _ ⟨w, rfl⟩, hm 3 ▸ hD.mul fun w => hd 3 _ ⟨w, rfl⟩⟩
  have hΦ0 : ∏ j, D j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    fin_cases j
    exacts [nA, nB, nC, nD]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, eval x₀ (∏ j, D j) ≠ 0 := by
    by_contra! h0
    exact hΦ0 (MvPolynomial.funext fun x => by rw [h0, map_zero])
  rw [finrank_eq_one_iff_of_nonzero' (⟨_, joint_of_four h hΦ⟩ : jointHW μ μ')
    fun e => hΦ0 (congrArg Subtype.val e)]
  rintro ⟨P, hP⟩
  by_cases h0 : P = 0
  · exact ⟨0, Subtype.ext (by simp [h0])⟩
  obtain ⟨α', β', γ', δ', h', qA, qB, qC, qD⟩ := four_of_joint h0 hP
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.unique h'
  refine ⟨eval x₀ P / eval x₀ (∏ j, D j), Subtype.ext (MvPolynomial.funext fun x => ?_)⟩
  have key := GlobalTheory.Harm.HighestUnique.eval_mul_prod_eq B hB4 D
    (fun j x x' hx => GlobalTheory.Harm.HighestUnique.eval_congr_vars fun v hv => hx v (hv4 j v hv)) P ?_ ?_
    x₀ x
  · rw [← map_prod, ← map_prod] at key
    change eval x (_ • ∏ j, D j) = eval x P
    rw [smul_eval, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ hx₀]
  · have g : ∀ {m n : ℕ} {z : Fin m × Fin n → Ln p q r s} {F : Pol p q r s},
        (∃ Q : Pol p q r s, (∀ w, z w ∉ Q.vars) ∧ P = Q * F) →
        ∃ Q : Pol p q r s, (∀ v ∈ Set.range z, v ∉ Q.vars) ∧ P = Q * F := by
      rintro m n z F ⟨Q, h1, h2⟩
      exact ⟨Q, by rintro _ ⟨w, rfl⟩; exact h1 w, h2⟩
    intro j
    fin_cases j
    exacts [g (exists_eq_mul_minorPoly _ _ _ _ iA α a1 a2 P qA),
      g (exists_eq_mul_minorPoly _ _ _ _ iB β b1 b2 P qB),
      g (exists_eq_mul_minorPoly _ _ _ _ iC γ c1 c2 P qC),
      g (exists_eq_mul_minorPoly _ _ _ _ iD δ d1 d2 P qD)]
  · rintro ⟨a | a, c | c⟩ -
    · exact ⟨0, (c, a), rfl⟩
    · exact ⟨1, (c.rev, a.rev), by simp [rv, zB]⟩
    · exact ⟨3, (c.rev, a.rev), by simp [rv, zD]⟩
    · exact ⟨2, (c, a), rfl⟩
end GlobalTheory.JointHarm

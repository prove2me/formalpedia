-- Prove2me | solution 1 for GlobalTheory.exists_weierstrassP_mul_ode
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:07:44.830055+00:00
-- url     : https://prove2.me/submissions/0f8d6d6d-2cad-48ac-9538-0077ee11a015

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsWeierstrassPMulOde
import Theorems.hex_52.hex_e6.Thm_GlobalTheory_relIndex_mul_periodLattice
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f1.hex_47.Thm_GlobalTheory_derivWeierstrassP_mul_eq
import Theorems.hex_30.hex_8d.Thm_GlobalTheory_exists_weierstrassP_eq
import Theorems.hex_ab.hex_14.Thm_GlobalTheory_exists_weierstrassP_mul_eq_div
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (L : PeriodPair) (α : ℂ) (N : ℕ), α ≠ 0 → (∀ l ∈ L.lattice, α * l ∈ L.lattice) → ‖α‖ ^ 2 = N → ∃ A D : ℂ[X], D ≠ 0 ∧ A.natDegree = N ∧ D.natDegree + 1 = N ∧ (∀ z, α * z ∉ L.lattice → D.eval (L.weierstrassP z) ≠ 0 ∧ L.weierstrassP (α * z) = A.eval (L.weierstrassP z) / D.eval (L.weierstrassP z)) ∧ C (α ^ 2) * D * (4 * A ^ 3 - C L.g₂ * A * D ^ 2 - C L.g₃ * D ^ 3) = (derivative A * D - A * derivative D) ^ 2 * (4 * X ^ 3 - C L.g₂ * X - C L.g₃) := by
  intro L α N h0 hα hN
  obtain ⟨A, D, -, -, hmon, -, -, hA, hD, hz, hdiv⟩ :=
    exists_weierstrassP_mul_eq_div h0 hα ⊤ trivial trivial trivial (fun _ _ _ => trivial)
  have hAN : A.natDegree = N := by
    have := relIndex_mul_periodLattice L h0 hα
    rw [← hA, hN] at this
    exact_mod_cast this
  refine ⟨A, D, hmon.ne_zero, hAN, hD.trans hAN, fun z hz' => ⟨?_, hdiv z hz'⟩, ?_⟩
  · intro h
    exact hz' ((hz z (fun hl => hz' (hα z hl))).mp h)
  · apply Polynomial.eq_of_infinite_eval_eq
    have hfin : {x : ℂ | D.IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot hmon.ne_zero
    refine hfin.infinite_compl.mono ?_
    intro x hx
    obtain ⟨z, hzL, rfl⟩ := exists_weierstrassP_eq L x
    have hx' : D.eval (L.weierstrassP z) ≠ 0 := hx
    have hαz : α * z ∉ L.lattice := fun h => hx' ((hz z hzL).mpr h)
    have e1 := derivWeierstrassP_mul_eq hα hdiv hαz hx'
    have e2 := L.derivWeierstrassP_sq z hzL
    have e3 := L.derivWeierstrassP_sq _ hαz
    rw [hdiv z hαz] at e3
    simp only [Set.mem_ofPred_eq, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_ofNat] at e1 ⊢
    rw [← e2]
    have e4 := congrArg (· ^ 2) e1
    simp only [mul_pow] at e4
    rw [e3] at e4
    field_simp at e4
    linear_combination e4
end GlobalTheory

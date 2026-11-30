-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.hw_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:31:11.224694+00:00
-- url     : https://prove2.me/submissions/43de7038-0492-4fbb-afc1-f575a640700d

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_FiltrationEquivalenceRelation_ht_lt
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_diag
import Theorems.hex_3b.hex_a1.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_comm
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_54.hex_ff.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_EN
import Theorems.hex_32.hex_64.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ph_norm
import Theorems.hex_91.hex_de.Thm_GlobalTheory_FiltrationEquivalenceRelation_sum_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution (h : Rep E) (hU : KSt E U) (hπ : IsPr π U) {Λ : Ix p q → ℝ}
    (hΛ : ∀ ν, ∀ v ∈ U, v ≠ 0 → Hw E ν v → ν = Λ) {ν : Ix p q → ℝ} {y : V} (hy : Hw E ν y)
    (h0 : Ph E π 1 y ≠ 0) : ∃ c d, ¬ sameBlock c d ∧
      ∀ a, ν a = Λ a - (if a = c then 1 else 0) + (if a = d then 1 else 0) := by
  have hne : ∃ β : Ix p q × Ix p q, π (Nc E β.1 β.2 y) ≠ 0 := by
    by_contra hh
    push Not at hh
    apply h0
    rw [← norm_eq_zero, ← pow_eq_zero_iff (two_ne_zero), Ph_norm, sum_one (fun T => ‖π (T y)‖ ^ 2)]
    have : ∀ c d, π (Nc E c d y) = 0 := fun c d => hh (c, d)
    simp [this]
  obtain ⟨⟨c, d⟩, hcd, hmax⟩ := Set.exists_max_image {β : Ix p q × Ix p q | π (Nc E β.1 β.2 y) ≠ 0}
    (fun β => ht β.1 - ht β.2) (Set.toFinite _) hne
  simp only [Set.mem_ofPred_eq] at hcd hmax
  have hns : ¬ sameBlock c d := fun h' => hcd (by simp [Nc, h'])
  have hw : Hw E (fun a => ν a + (if a = c then 1 else 0) - (if a = d then 1 else 0)) (π (Nc E c d y)) := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [← hπ.comm h hU (sb_refl a), ← map_smul]
      congr 1
      simp only [Nc, hns, if_false]
      rw [h.diag, hy.1, map_smul, ← add_smul]
      congr 1
      split_ifs <;> push_cast <;> ring
    · have hl := ht_lt hab
      rw [← hπ.comm h hU (posC_sb hab), h.EN (posC_sb hab), hy.2 a b hab, map_zero, zero_add, map_sub]
      have e1 : π (if b = c then Nc E a d y else 0) = 0 := by
        split_ifs with h1
        · subst h1
          by_contra hh
          have := hmax (a, d) hh
          simp only at this
          linarith
        · simp
      have e2 : π (if d = a then Nc E c b y else 0) = 0 := by
        split_ifs with h1
        · subst h1
          by_contra hh
          have := hmax (c, b) hh
          simp only at this
          linarith
        · simp
      rw [e1, e2, sub_zero]
  have := hΛ _ _ (hπ.1 _) hcd hw
  refine ⟨c, d, hns, fun a => ?_⟩
  rw [← this]; ring
end GlobalTheory.FiltrationEquivalenceRelation

-- Prove2me | solution 1 for GlobalTheory.JointHarm.Minor.rowDer_lead_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:18:31.341493+00:00
-- url     : https://prove2.me/submissions/dfa671df-bf18-4139-88ae-53231e6298d2

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Theorems.hex_f2.hex_4e.Thm_GlobalTheory_JointHarm_Minor_derivation_det
import Theorems.hex_bc.hex_34.Thm_GlobalTheory_JointHarm_Minor_rowDer_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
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


section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
namespace GlobalTheory.JointHarm.Minor
variable {σ : Type} {p r : ℕ}
private theorem coordDer_lead_eq_sum_det_replaced (z : Fin p × Fin r → σ) (hz : Function.Injective z) {n : ℕ}
    (hp : n ≤ p) (hr : n ≤ r) (a b : Fin p) :
    rowDer z a b (lead z hp hr) = ∑ i : Fin n,
      if Fin.castLE hp i = b then
        ((Matrix.of fun c d : Fin n =>
          (X (z (Fin.castLE hp c, Fin.castLE hr d)) : MvPolynomial σ ℂ)).updateRow i
            fun d => X (z (a, Fin.castLE hr d))).det
      else 0 := by
  unfold lead
  rw [derivation_det]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Fin.castLE hp i = b
  · rw [if_pos h]
    congr 2
    funext d
    simp only [Matrix.of_apply, rowDer_X z hz, if_pos h]
  · rw [if_neg h]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro d
    simp only [Matrix.updateRow_self, Matrix.of_apply, rowDer_X z hz, if_neg h]
end GlobalTheory.JointHarm.Minor
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor
variable {σ : Type} {p r : ℕ}
namespace GlobalTheory.JointHarm.Minor
theorem _root_.solution (z : Fin p × Fin r → σ) (hz : Function.Injective z) {n : ℕ}
    (hp : n ≤ p) (hr : n ≤ r) (a : Fin p) :
    rowDer z a a (lead z hp hr) = (if a.val < n then (1 : ℂ) else 0) • lead z hp hr := by
  rw [coordDer_lead_eq_sum_det_replaced z hz hp hr]
  by_cases ha : (a : ℕ) < n
  · rw [if_pos ha, one_smul, Finset.sum_eq_single ⟨a, ha⟩]
    · rw [if_pos (show Fin.castLE hp ⟨a, ha⟩ = a from rfl)]
      unfold lead
      congr 1
      exact Matrix.updateRow_eq_self _ _
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Fin.ext (show (j : ℕ) = a from congrArg Fin.val h))
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg ha, zero_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro h
    apply ha
    rw [← h]
    exact i.isLt
end GlobalTheory.JointHarm.Minor

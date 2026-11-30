-- Prove2me | solution 1 for P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:39:46.590722+00:00
-- url     : https://prove2.me/submissions/81845029-5ede-40eb-a721-958cf00ada19

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_JointHarm_Minor_derivation_prod_pow
import Theorems.hex_72.hex_db.Thm_GlobalTheory_JointHarm_Minor_rowOp_eq_rowDer
import Theorems.hex_11.hex_b4.Thm_GlobalTheory_JointHarm_Minor_rowDer_lead_of_lt
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_JointHarm_Minor_rowDer_lead_self
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_JointHarm_Minor_telescope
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



set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor
variable {σ : Type} {p r : ℕ}
namespace GlobalTheory.JointHarm.Minor
theorem _root_.solution (z : Fin p × Fin r → σ) (hz : Function.Injective z) (α : ℕ → ℕ) (hα : Antitone α)
    (m : ℕ) (h0 : ∀ i, m ≤ i → α i = 0) (hp : ∀ i : Fin m, i.val + 1 ≤ p)
    (hr : ∀ i : Fin m, i.val + 1 ≤ r) :
    (∀ a b : Fin p, a < b →
      rowOp ℂ z a b (∏ i : Fin m, lead z (hp i) (hr i) ^ (α i - α (i + 1))) = 0) ∧
    ∀ a : Fin p, rowOp ℂ z a a (∏ i : Fin m, lead z (hp i) (hr i) ^ (α i - α (i + 1))) =
      (α a : ℂ) • ∏ i : Fin m, lead z (hp i) (hr i) ^ (α i - α (i + 1)) := by
  constructor
  · intro a b hab
    rw [rowOp_eq_rowDer, derivation_prod_pow (rowDer z a b) Finset.univ
      (fun i => lead z (hp i) (hr i)) (fun i => α i - α (i + 1)) (fun _ => 0)
      (fun i => rowDer_lead_of_lt z hz (hp i) (hr i) hab)]
    simp
  · intro a
    rw [rowOp_eq_rowDer, derivation_prod_pow (rowDer z a a) Finset.univ
      (fun i => lead z (hp i) (hr i)) (fun i => α i - α (i + 1))
      (fun i : Fin m => if (a : ℕ) < i.val + 1 then (1 : ℂ) else 0)
      (fun i => rowDer_lead_self z hz (hp i) (hr i) a)]
    congr 1
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ((α i - α (i + 1) : ℕ) : ℂ) * (if (a : ℕ) < i + 1 then 1 else 0)) m,
      telescope α hα a m]
    by_cases h : (a : ℕ) ≤ m
    · rw [if_pos h, h0 m le_rfl, Nat.cast_zero, sub_zero]
    · rw [if_neg h, h0 a (by omega), Nat.cast_zero]
end GlobalTheory.JointHarm.Minor

-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.rev_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:17:36.551687+00:00
-- url     : https://prove2.me/submissions/9d62eff6-c343-483e-88cb-3e84680c11ad

import Mathlib
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Theorems.hex_26.hex_6e.Thm_Formalism_L2_SG_Pf_WFL_Qm_mulVec_mem_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8b.hex_ff.Thm_Formalism_L2_SG_Pf_WFL_Qi_e
import Theorems.hex_6b.hex_1d.Thm_Formalism_L2_SG_Pf_WFL_Qi_mulVec
import Theorems.hex_f5.hex_58.Thm_Formalism_L2_SG_Pf_WFL_Qi_mul_Qm
import Theorems.hex_ac.hex_26.Thm_Formalism_L2_SG_Pf_WFL_Qm_mul_Qi
import Theorems.hex_13.hex_5a.Thm_Formalism_L2_SG_Pf_WFL_colQ_eI
import Theorems.hex_5e.hex_a8.Thm_Formalism_L2_SG_Pf_WFL_eI_val
import Theorems.hex_15.hex_a2.Thm_Formalism_L2_SG_Pf_WFL_esI_val
import Theorems.hex_fc.hex_2b.Thm_Formalism_L2_SG_Pf_WFL_mat_apply_bvec
import Theorems.hex_d6.hex_07.Thm_Formalism_L2_SG_Pf_WFL_sgn_esI
import Theorems.hex_fa.hex_9b.Thm_Formalism_L2_SG_Pf_WFL_sig_esI_eq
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
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open scoped InnerProductSpace
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (hF : IsFrameJ ε e f wf z0) {zB z : Fin (2 * r + k + 1) → ℂ} (hz : Qm e f wf z0 *ᵥ zB = z)
    (hzB : ∀ i : Fin (2 * r + k + 1), i.val < r ∨ r + k < i.val → zB i = 0)
    {m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hm : m ∈ Nset k r) :
    InN ε e z (Qm e f wf z0 * m * Qi ε e f wf z0) := by
  obtain ⟨-, hcol, hW⟩ := hm
  have hQz : Qi ε e f wf z0 *ᵥ z = zB := by rw [← hz, Matrix.mulVec_mulVec, Qi_mul_Qm hF, Matrix.one_mulVec]
  have key : ∀ y : Fin (2 * r + k + 1) → ℂ,
      (Qm e f wf z0 * m * Qi ε e f wf z0 - 1) *ᵥ y = Qm e f wf z0 *ᵥ ((m - 1) *ᵥ (Qi ε e f wf z0 *ᵥ y)) := by
    intro y
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.one_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Qm_mul_Qi hF, Matrix.one_mulVec]

  have hcolX : ∀ (b : Fin r) (j : Fin (2 * r + k + 1)), b.val ≤ j.val → (m - 1) j (eI k r b) = 0 := by
    intro b j hj
    rw [Matrix.sub_apply, hcol b j hj, Matrix.one_apply]; split_ifs <;> simp
  have hcolW : ∀ i j : Fin (2 * r + k + 1), r ≤ i.val → i.val ≤ r + k → r ≤ j.val → (m - 1) j i = 0 := by
    intro i j hi1 hi2 hj
    rw [Matrix.sub_apply, hW j i hi1 hi2 hj, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩
  · rw [key, Qi_e hF]
    refine Qm_mulVec_mem_span (le_of_lt a.isLt) _ fun j hj => ?_
    rw [← mat_apply_bvec]; exact hcolX a j hj
  · rw [key, hQz]
    refine Qm_mulVec_mem_span le_rfl _ fun j hj => ?_
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < r ∨ r + k < i.val
    · rw [hzB i hi, mul_zero]
    · push_neg at hi; rw [hcolW i j hi.1 hi.2 hj, zero_mul]
  · rw [key]
    refine Qm_mulVec_mem_span le_rfl _ fun j hj => ?_
    rw [show ((m - 1) *ᵥ (Qi ε e f wf z0 *ᵥ y)) j = ∑ i, (m - 1) j i * (Qi ε e f wf z0 *ᵥ y) i from rfl]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi1 : i.val < r
    · have : i = eI k r ⟨i.val, hi1⟩ := Fin.ext (by rw [eI_val])
      rw [this, hcolX _ j (by simp only; omega), zero_mul]
    · by_cases hi2 : i.val ≤ r + k
      · rw [hcolW i j (by omega) hi2 hj, zero_mul]
      ·
        have hi3 : 2 * r + k - i.val < r := by have := i.isLt; omega
        have : i = esI k r ⟨2 * r + k - i.val, hi3⟩ := Fin.ext (by rw [esI_val]; simp only; have := i.isLt; omega)
        rw [this, Qi_mulVec, sgn_esI, sig_esI_eq, colQ_eI, hy, mul_zero, mul_zero]
end Formalism.L2.SG.Pf.WFL

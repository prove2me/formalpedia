-- Prove2me | solution 1 for PI.AmpRootCommon.mul_Fm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:09:19.296048+00:00
-- url     : https://prove2.me/submissions/ef64e34c-e74f-44eb-b1c1-fc05ac8b188c

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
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
open Matrix
noncomputable section
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace PI.AmpRootCommon
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ Nset k r) :
    a * Fm k r z = Fm k r z * flagMat k r z a := by
  ext i b
  have hF1 : ∀ c : Fin r, fvec k r z (Fin.castSucc c) = bvec (eI k r c) := by
    intro c
    unfold fvec
    rw [dif_pos (show (Fin.castSucc c).val < r from c.isLt)]
    rfl
  have hF2 : fvec k r z (Fin.last r) = z := by
    unfold fvec
    rw [dif_neg (show ¬ (Fin.last r).val < r from lt_irrefl r)]
  have hM1 : ∀ c : Fin r, flagMat k r z a (Fin.castSucc c) b = (a *ᵥ fvec k r z b) (eI k r c) := by
    intro c
    simp only [flagMat]
    rw [dif_pos (show (Fin.castSucc c).val < r from c.isLt)]
    rfl
  have hM2 : flagMat k r z a (Fin.last r) b = if Fin.last r = b then 1 else 0 := by
    simp only [flagMat]
    rw [dif_neg (show ¬ (Fin.last r).val < r from lt_irrefl r)]
  have hL : (a * Fm k r z) i b = (a *ᵥ fvec k r z b) i := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fm, Matrix.of_apply]
  rw [hL, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Fm, Matrix.of_apply, hF1, hF2, hM1, hM2, bvec]
  by_cases hi : i.val < r
  · have hei : eI k r ⟨i.val, hi⟩ = i := Fin.ext rfl
    rw [Finset.sum_eq_single ⟨i.val, hi⟩, hei, hz i (Or.inl hi), Pi.single_eq_same, one_mul, zero_mul,
      add_zero]
    · intro c _ hc
      rw [Pi.single_eq_of_ne, zero_mul]
      intro h
      apply hc
      have h' := congrArg Fin.val h
      have hv : (eI k r c).val = c.val := rfl
      exact Fin.ext (by rw [← hv, ← h'])
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hsum : ∑ c : Fin r, (Pi.single (eI k r c) (1 : ℂ) : Fin (2 * r + k + 1) → ℂ) i * (a *ᵥ fvec k r z b) (eI k r c) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      rw [Pi.single_eq_of_ne, zero_mul]
      intro h
      have h' := congrArg Fin.val h
      have hv : (eI k r c).val = c.val := rfl
      have hc := c.isLt
      omega
    rw [hsum, zero_add]
    by_cases hb : Fin.last r = b
    · subst hb
      rw [if_pos rfl, mul_one, hF2]
      have hterm : ∀ j, a i j * z j = if j = i then z i else 0 := by
        intro j
        by_cases hjW : r ≤ j.val ∧ j.val ≤ r + k
        · rw [ha.2.2 i j hjW.1 hjW.2 (by omega)]
          by_cases hij : i = j
          · subst hij
            simp
          · rw [if_neg hij, if_neg (Ne.symm hij), zero_mul]
        · rw [hz j (by omega), mul_zero]
          split_ifs with hij
          · subst hij
            exact (hz _ (by omega)).symm
          · rfl
      simp [Matrix.mulVec, dotProduct, hterm]
    · rw [if_neg hb, mul_zero]
      have hbr : b.val < r := by
        have := b.isLt
        have : b.val ≠ r := fun h => hb (Fin.ext h.symm)
        omega
      have hfb : fvec k r z b = bvec (eI k r ⟨b.val, hbr⟩) := by
        unfold fvec
        rw [dif_pos hbr]
      rw [hfb]
      unfold bvec
      have hcol : (a *ᵥ Pi.single (eI k r ⟨b.val, hbr⟩) (1 : ℂ)) i = a i (eI k r ⟨b.val, hbr⟩) := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, ha.2.1 ⟨b.val, hbr⟩ i (by show b.val ≤ i.val; omega), if_neg]
      intro h
      have h' := congrArg Fin.val h
      have hv : (eI k r ⟨b.val, hbr⟩).val = b.val := rfl
      omega
end PI.AmpRootCommon

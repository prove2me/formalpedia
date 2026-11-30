-- Prove2me | solution 1 for GlobalTheory.Mean4O.Calc.top_add_ar_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:15:03.103909+00:00
-- url     : https://prove2.me/submissions/d71717a8-3560-4d4c-aa54-51c12a6065f5

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDifferenceTelescoping
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b8.hex_0f.Thm_GlobalTheory_ChernLevineNirenberg_step
import Theorems.hex_49.hex_a4.Thm_GlobalTheory_Mean4O_Cauchy_smooth_sub
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
namespace Calc
theorem _root_.solution {e : ℕ} (M : Man e) (K : Calc M) (v : K.V) (φ φ' : M.Fun) (hφ : M.Smooth φ)
    (hφ' : M.Smooth φ') :
    K.top (v + K.ar φ) - K.top (v + K.ar φ') = ∑ i ∈ Finset.range (e + 1),
      M.int (fun k : Fin e => K.c1 (if (k : ℕ) < i then v + K.ar φ else v + K.ar φ')) (φ - φ') := by
  set a := v + K.ar φ
  set b := v + K.ar φ'
  let w : ℕ → Fin (e + 1) → K.V := fun i k => if (k : ℕ) < i then a else b
  let g : ℕ → ℝ := fun i => K.num (w i)
  have hs : M.Smooth (φ - φ') := fun σ => GlobalTheory.Mean4O.Cauchy.smooth_sub (hφ σ) (hφ' σ)
  have h0 : g 0 = K.top b := by
    simp only [g, w, Calc.top]; congr 1
  have hN : g (e + 1) = K.top a := by
    simp only [g, w, Calc.top]; congr 1; funext k; simp [k.isLt]
  have hab : a - b = K.ar (φ - φ') := by simp [a, b, map_sub]
  have step : ∀ i ∈ Finset.range (e + 1), g (i + 1) - g i =
      M.int (fun k : Fin e => K.c1 (if (k : ℕ) < i then a else b)) (φ - φ') := by
    intro i hi
    have hi' : i < e + 1 := Finset.mem_range.1 hi
    let j : Fin (e + 1) := ⟨i, hi'⟩
    let p : Fin e → K.V := fun k => if (k : ℕ) < i then a else b
    have hw : ∀ x, Function.update (w i) j x = j.insertNth x p := by
      intro x; funext k
      rcases eq_or_ne k j with rfl | hk
      · simp
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Function.update_of_ne hk, Fin.insertNth_apply_succAbove]
        simp only [w, p]
        rcases Nat.lt_or_ge (m : ℕ) i with hm | hm
        · have : j.succAbove m = m.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, j, hm])
          rw [this]; simp [hm]
        · have : j.succAbove m = m.succ := Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, j, hm])
          rw [this]; simp only [Fin.val_succ]; rw [if_neg (by omega), if_neg (by omega)]
    have e1 : w (i + 1) = Function.update (w i) j a := by
      funext k
      rcases eq_or_ne k j with rfl | hk
      · simp [w, j]
      · rw [Function.update_of_ne hk]
        have : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
        simp only [w]
        rcases lt_or_gt_of_ne this with h | h
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg (by omega)]
    have e2 : w i = Function.update (w i) j b := by
      symm; rw [Function.update_eq_self_iff]; simp [w, j]
    have : g (i + 1) - g i = K.num (Function.update (w i) j (a - b)) := by
      simp only [g]; rw [e1, MultilinearMap.map_update_sub]; congr 1; rw [← e2]
    rw [this, hab, hw, ← K.symm _ j.cycleRange.symm, Fin.insertNth_comp_cycleRange_symm, K.num_ar _ hs]
  rw [← h0, ← hN, ← Finset.sum_range_sub g (e + 1)]
  exact Finset.sum_congr rfl step
end Calc
end GlobalTheory.Mean4O

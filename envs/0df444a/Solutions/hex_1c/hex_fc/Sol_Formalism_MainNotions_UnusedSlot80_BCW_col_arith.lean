-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCW.col_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:06:42.237104+00:00
-- url     : https://prove2.me/submissions/9ca40f82-206c-4b2f-bc1c-8e43ecf2abcf

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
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
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
namespace Formalism.MainNotions.UnusedSlot80.BCW
theorem _root_.solution (n mm' k' : ℕ) (f Lq K : ℕ∞) (x : ℝ) (hn : 0 < n) (hK : K ≠ ⊤)
    (A : (n : ℕ∞) * Lq ≤ f * mm') (B : f * k' = n * K) (hx : (mm' : ℝ) ≤ x * k') :
    ∃ mm k : ℕ, Lq = mm ∧ K = k ∧ (mm : ℝ) ≤ x * k := by
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hK
  have hn0 : (n : ℕ∞) ≠ 0 := by exact_mod_cast hn.ne'
  rcases Nat.eq_zero_or_pos k' with h0 | hpos
  · subst h0
    have hm : mm' = 0 := by
      have h := hx
      simp at h
      exact_mod_cast h
    subst hm
    simp only [Nat.cast_zero, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at A B
    have hL : Lq = 0 := A.resolve_left hn0
    have hk0 : (k : ℕ∞) = 0 := (mul_eq_zero.1 B.symm).resolve_left hn0
    refine ⟨0, 0, by rw [hL]; rfl, by rw [hk0]; rfl, by simp⟩
  · have hf : f ≠ ⊤ := by
      intro hft
      rw [hft, ENat.top_mul (by exact_mod_cast hpos.ne')] at B
      exact ENat.coe_ne_top _ (by exact_mod_cast B.symm)
    obtain ⟨f0, rfl⟩ := ENat.ne_top_iff_exists.1 hf
    have hL : Lq ≠ ⊤ := by
      intro hLt
      rw [hLt, ENat.mul_top hn0] at A
      exact ENat.coe_ne_top _ (top_le_iff.1 (by exact_mod_cast A))
    obtain ⟨mm, rfl⟩ := ENat.ne_top_iff_exists.1 hL
    have A' : n * mm ≤ f0 * mm' := by exact_mod_cast A
    have B' : f0 * k' = n * k := by exact_mod_cast B
    refine ⟨mm, k, rfl, rfl, ?_⟩
    have A'' : (n : ℝ) * mm ≤ f0 * mm' := by exact_mod_cast A'
    have B'' : (f0 : ℝ) * k' = n * k := by exact_mod_cast B'
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : (n : ℝ) * mm ≤ n * (x * k) :=
      calc (n : ℝ) * mm ≤ f0 * mm' := A''
        _ ≤ f0 * (x * k') := mul_le_mul_of_nonneg_left hx (by positivity)
        _ = x * (f0 * k') := by ring
        _ = n * (x * k) := by rw [B'']; ring
    exact le_of_mul_le_mul_left this hn'
end Formalism.MainNotions.UnusedSlot80.BCW

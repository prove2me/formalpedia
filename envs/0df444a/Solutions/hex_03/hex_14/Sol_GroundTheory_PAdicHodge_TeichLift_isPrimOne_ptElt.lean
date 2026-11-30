-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.isPrimOne_ptElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:23:38.678508+00:00
-- url     : https://prove2.me/submissions/19a9e405-5b75-4a46-8f08-1300917298f0

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_77.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_PrefixLe_mono
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_69.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_succ
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff
import Theorems.hex_2e.hex_92.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_add
import Theorems.hex_6c.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_neg_iff
import Theorems.hex_79.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_teich_add_sub_of_le
import Theorems.hex_1a.hex_e8.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_succ_f7b410ef729e
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_01.hex_4e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_eq_teich_add___mul_tail_16271f5c650a
import Theorems.hex_17.hex_cc.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_red___ee117558e102
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int}
variable (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {c : L} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) : T.IsPrimOne (T.ptElt hc1.le) where
  coeff_zero_ne := by
    rw [coeff_zero, coe_ptElt, map_sub, red_π, red_teich, zero_sub, neg_ne_zero]; exact hc0
  norm_coeff_zero_lt := by
    rw [coeff_zero, coe_ptElt, map_sub, red_π, red_teich, zero_sub, norm_neg]; exact hc1
  norm_coeff_one := by
    rw [coe_ptElt]
    set D := T.π - T.teich c with hDdef
    have hDint : D ∈ T.int := (T.ptElt hc1.le).2
    have hH : T.PrefixLe (T.teich c + T.teich (-c)) 1 ‖c‖ := by
      have h := T.prefixLe_teich_add_sub_of_le (a := c) (e := -c) (B := ‖c‖) (δ := ‖c‖) le_rfl
        (by rw [norm_neg]) (norm_nonneg _) le_rfl 1
      rw [add_neg_cancel, T.teich_zero, ← Real.rpow_add' (norm_nonneg c) (by simp), sub_add_cancel,
        Real.rpow_one] at h
      rw [← T.prefixLe_neg_iff]
      simpa [sub_eq_add_neg, add_comm] using h
    have hredD : T.red D = -c := by rw [hDdef, map_sub, red_π, red_teich, zero_sub]
    have hD : D = T.teich (-c) + T.π * T.tail D := by
      have := T.eq_teich_add_π_mul_tail D; rwa [hredD] at this
    have hπt : T.π * T.tail D = T.π - (T.teich c + T.teich (-c)) := by
      have e := hD; rw [hDdef] at e ⊢; linear_combination -e
    have hc1D : T.coeff D 1 = T.coeff (T.π - (T.teich c + T.teich (-c))) 1 := by
      rw [← hπt, coeff_π_mul_succ, coeff_succ]
    rw [hc1D]
    refine le_antisymm ?_ ?_
    · rw [← hc1D]; exact (T.mem_int_iff.1 hDint) 1
    · by_contra hlt
      push_neg at hlt
      set β := max ‖c‖ ‖T.coeff (T.π - (T.teich c + T.teich (-c))) 1‖
      have hβ : β < 1 := max_lt hc1 hlt
      have h1 : T.PrefixLe (T.π - (T.teich c + T.teich (-c))) 1 β := by
        intro m hm
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · rw [← hπt, coeff_π_mul_zero, norm_zero]; exact le_max_of_le_left (norm_nonneg _)
        · exact le_max_right _ _
      have h2 := T.prefixLe_add h1 (hH.mono (le_max_left _ _))
      rw [sub_add_cancel] at h2
      have h3 := h2 1 le_rfl
      have h4 : T.coeff T.π 1 = 1 := by
        have := T.coeff_π_mul_succ 1 0
        rw [mul_one] at this
        rw [this, coeff_zero, map_one]
      rw [h4, norm_one] at h3
      linarith
end GroundTheory.PAdicHodge.TeichLift

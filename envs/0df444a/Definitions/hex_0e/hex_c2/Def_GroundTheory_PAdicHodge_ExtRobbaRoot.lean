-- Prove2me | Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
-- name    : GroundTheory_PAdicHodge_ExtRobbaRoot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:38.821804+00:00
-- url     : https://prove2.me/theorems/0ec2e284-db14-515b-a5ff-30f48c44f33d
-- title:
--   Ext Robba Root
-- statement:
--   Definitions and structural lemmas for Ext Robba Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_d1.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_coeffHolderExp_pos_le_one
import Theorems.hex_99.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_exists_lift_value
import Theorems.hex_f3.hex_2d.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Econ
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff
import Theorems.hex_ae.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_add_sub_le
import Theorems.hex_84.hex_bd.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_neg
import Theorems.hex_17.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe
import Theorems.hex_4e.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_eq_zero_iff
import Theorems.hex_b1.hex_e1.Thm_GroundTheory_PAdicHodge_TeichLift_tail_mem_int
import Theorems.hex_01.hex_4e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_eq_teich_add___mul_tail_16271f5c650a
import Theorems.hex_19.hex_f1.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_prefixLe___pow_mul_teich_fc75b8d33f82
import Theorems.hex_93.hex_2e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptE___pow_dac862aae13e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
namespace TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
theorem teich_mul_int_mem_Econ (z : L) {V : Γ} (hV : V ∈ T.int) (ρ0 : Set.Ioo (0 : ℝ) 1) :
    algebraMap Γ T.B (T.teich z * V) ∈ T.Econ ρ0 := by
  rw [mem_Econ, coeffB_algebraMap]
  exact T.convergesAt_zcoeff_mul ρ0.2.1 ρ0.2.2 (T.convergesAt_teich z _)
    (T.convergesAt_of_mem_int hV ρ0.2.1 ρ0.2.2)
def liftExt (ρ0 : Set.Ioo (0 : ℝ) 1) (z : L) {V : Γ} (hV : V ∈ T.int) : T.RobbaExt ρ0 :=
  ((⟨algebraMap Γ T.B (T.teich z * V), T.teich_mul_int_mem_Econ z hV ρ0⟩ : T.Econ ρ0) :
    T.RobbaExt ρ0)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
theorem convergesAt_one_ptRad : ConvergesAt (T.zcoeff (1 : Γ)) (T.ptRad ξ) := by
  rw [zcoeff_one]; exact convergesAt_pi_single _ _ _
theorem ptE_teich (a : L) : T.ptE hξ (T.teich a) = T.ptSharp hξ a := by
  have := T.ptE_teich_mul hξ a 1 (T.convergesAt_one_ptRad (ξ := ξ))
  rwa [mul_one, ptE_one, mul_one] at this
theorem ptE_π : T.ptE hξ T.π = T.ptPi hξ := by
  have := T.ptE_π_pow hξ 1
  rwa [pow_one, pow_one] at this
theorem ptEval_liftExt {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ ≤ ρ0) (z : L) {V : Γ}
    (hV : V ∈ T.int) :
    T.ptEval hξ hr (T.liftExt ρ0 z hV) = T.ptSharp hξ z * T.ptE hξ V := by
  rw [liftExt, ptEval_coe]
  show T.ptEvalB hξ (algebraMap Γ T.B (T.teich z * V)) = _
  rw [ptEvalB_algebraMap, T.ptE_teich_mul hξ z V
    (T.convergesAt_of_mem_int hV (T.ptRad_pos' hξ) (T.ptRad_lt_one' hξ))]
theorem norm_ptE_int_le {Y : Γ} (hY : Y ∈ T.int) :
    ‖T.ptE hξ Y‖ ≤ max ‖T.red Y‖ (T.ptRad ξ) := by
  have hr0 := T.ptRad_pos' hξ
  have hr1 := T.ptRad_lt_one' hξ
  have ht := T.tail_mem_int hY
  have htc := T.convergesAt_of_mem_int ht hr0 hr1
  have hc1 : ConvergesAt (T.zcoeff (T.teich (T.red Y))) (T.ptRad ξ) := T.convergesAt_teich _ _
  have hc2 : ConvergesAt (T.zcoeff (T.π * T.tail Y)) (T.ptRad ξ) :=
    T.convergesAt_zcoeff_mul hr0 hr1 (T.convergesAt_π _) htc
  have hYe := T.eq_teich_add_π_mul_tail Y
  have e : T.ptE hξ Y = T.ptSharp hξ (T.red Y) + T.ptPi hξ * T.ptE hξ (T.tail Y) := by
    conv_lhs => rw [hYe]
    rw [T.ptE_add hξ hc1 hc2, T.ptE_mul hξ (T.convergesAt_π _) htc, ptE_teich, ptE_π]
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [norm_ptSharp]
  · rw [norm_mul, norm_ptPi]
    have h1 : ‖T.ptE hξ (T.tail Y)‖ ≤ 1 :=
      (T.norm_ptE_le hξ htc).trans (T.gaussNorm_le_one_of_mem_int ht hr0 hr1.le)
    calc ‖T.coeff (ξ : Γ) 0‖ * ‖T.ptE hξ (T.tail Y)‖ ≤ ‖T.coeff (ξ : Γ) 0‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = T.ptRad ξ := mul_one _
theorem exists_lift_value' (w : T.UntiltField hξ) :
    ∃ (z : L) (V : Γ) (hV : V ∈ T.int), ‖T.red V‖ = 1 ∧ ‖z‖ = ‖w‖ ∧
      T.ptSharp hξ z * T.ptE hξ V = w := by
  by_cases hw0 : w = 0
  · refine ⟨0, 1, T.int.one_mem, by rw [map_one, norm_one], by rw [hw0, norm_zero, norm_zero], ?_⟩
    rw [map_zero, zero_mul, hw0]
  obtain ⟨d, hd⟩ := NormedField.exists_lt_norm L ‖w‖
  have hd0 : d ≠ 0 := by rintro rfl; rw [norm_zero] at hd; exact absurd hd (not_lt.2 (norm_nonneg _))
  have hsd : T.ptSharp hξ d ≠ 0 := T.sharp_ne_zero hξ hd0
  set w' := w / T.ptSharp hξ d with hw'
  have hw'1 : ‖w'‖ ≤ 1 := by
    rw [hw', norm_div, norm_ptSharp, div_le_one (norm_pos_iff.2 hd0)]; exact hd.le
  obtain ⟨z', hz', V, hV, hVe⟩ := T.exists_lift_value hξ hw'1
  have hr0 := T.ptRad_pos' hξ
  have hr1 := T.ptRad_lt_one' hξ
  have hVc := T.convergesAt_of_mem_int hV hr0 hr1
  rw [T.ptE_teich_mul hξ z' V hVc] at hVe
  have hw'0 : w' ≠ 0 := div_ne_zero hw0 hsd
  have hz'0 : z' ≠ 0 := by
    rintro rfl; rw [map_zero, zero_mul] at hVe; exact hw'0 hVe.symm
  have hnV : ‖T.ptE hξ V‖ = 1 := by
    have := congrArg norm hVe
    rw [norm_mul, norm_ptSharp, hz'] at this
    have hpos : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
    field_simp at this
    nlinarith [this]
  have hred : ‖T.red V‖ = 1 := by
    refine le_antisymm (T.norm_red_le_one V hV) ?_
    have := T.norm_ptE_int_le hξ hV
    rw [hnV] at this
    rcases le_max_iff.1 this with h | h
    · exact h
    · exact absurd h (not_le.2 hr1)
  refine ⟨d * z', V, hV, hred, ?_, ?_⟩
  · rw [norm_mul, hz', hw', norm_div, norm_ptSharp]
    field_simp
  · rw [map_mul, mul_assoc, hVe, hw', mul_div_cancel₀ _ hsd]
theorem prefixLe_teich' (c : L) (n : ℕ) {b : ℝ} (hb : ‖c‖ ≤ b) : T.PrefixLe (T.teich c) n b := by
  have := T.prefixLe_π_pow_mul_teich 0 c n ((norm_nonneg c).trans hb) fun _ => hb
  rwa [pow_zero, one_mul] at this
section Taylor
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
variable (hr : T.ptRad ξ ≤ ρ0)
structure DivStep (y : T.RobbaExt ρ0) where

  z : L

  V : Γ
  hV : V ∈ T.int
  hred : ‖T.red V‖ = 1
  hz : ‖z‖ = ‖T.ptEval hξ hr y‖
  hval : T.ptSharp hξ z * T.ptE hξ V = T.ptEval hξ hr y

  next : T.RobbaExt ρ0
  eq : y = T.liftExt ρ0 z hV + T.ξExt ξ ρ0 * next
theorem nonempty_divStep (y : T.RobbaExt ρ0) : Nonempty (T.DivStep hξ hr y) := by
  obtain ⟨z, V, hV, hred, hz, hval⟩ := T.exists_lift_value' hξ (T.ptEval hξ hr y)
  have h0 : T.ptEval hξ hr (y - T.liftExt ρ0 z hV) = 0 := by
    rw [map_sub, T.ptEval_liftExt hξ hr z hV, hval, sub_self]
  obtain ⟨y', hy'⟩ := (T.ptEval_eq_zero_iff hξ hr _).1 h0
  exact ⟨⟨z, V, hV, hred, hz, hval, y', by rw [← hy']; ring⟩⟩
def divStep (y : T.RobbaExt ρ0) : T.DivStep hξ hr y := Classical.choice (T.nonempty_divStep hξ hr y)
def tay (x : T.RobbaExt ρ0) : ℕ → T.RobbaExt ρ0
  | 0 => x
  | j + 1 => (T.divStep hξ hr (tay x j)).next
variable {hξ hr}
end Taylor
section NonDeg
variable {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ < ρ0)
end NonDeg
section Move
theorem ultra_norm_sub_eq_left {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {a b : E} (h : ‖b‖ < ‖a‖) : ‖a - b‖ = ‖a‖ := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne'),
    norm_neg, max_eq_left h.le]
include hξ in
theorem norm_teich_le_one_of_lt {s : L} (hs : ‖s‖ < T.ptRad ξ) : ‖s‖ ≤ 1 :=
  (hs.trans (T.ptRad_lt_one' hξ)).le
include hξ in

def movePt {s : L} (hs : ‖s‖ < T.ptRad ξ) : T.int := ξ - T.teichInt (T.norm_teich_le_one_of_lt hξ hs)
theorem coe_movePt {s : L} (hs : ‖s‖ < T.ptRad ξ) : (T.movePt hξ hs : Γ) = ξ - T.teich s := rfl
theorem coeff_zero_movePt {s : L} (hs : ‖s‖ < T.ptRad ξ) :
    T.coeff (T.movePt hξ hs : Γ) 0 = T.coeff (ξ : Γ) 0 - s := by
  rw [coe_movePt, coeff_zero, coeff_zero, map_sub, red_teich]
theorem ptRad_movePt {s : L} (hs : ‖s‖ < T.ptRad ξ) : T.ptRad (T.movePt hξ hs) = T.ptRad ξ := by
  show ‖T.coeff (T.movePt hξ hs : Γ) 0‖ = ‖T.coeff (ξ : Γ) 0‖
  rw [coeff_zero_movePt]
  exact ultra_norm_sub_eq_left hs
theorem isPrimOne_movePt {s : L} (hs : ‖s‖ < T.ptRad ξ) : T.IsPrimOne (T.movePt hξ hs) where
  coeff_zero_ne := by
    intro h0
    have := T.ptRad_movePt hξ hs
    rw [ptRad, h0, norm_zero] at this
    exact (T.ptRad_pos' hξ).ne this
  norm_coeff_zero_lt := by
    have := T.ptRad_movePt hξ hs
    rw [ptRad] at this
    rw [this]; exact T.ptRad_lt_one' hξ
  norm_coeff_one := by
    have hs1 : ‖s‖ < 1 := hs.trans (T.ptRad_lt_one' hξ)
    have hx : T.PrefixLe (ξ : Γ) 1 1 := fun m _ => T.mem_int_iff.1 ξ.2 m
    have hy : T.PrefixLe (-T.teich s) 1 ‖s‖ := T.prefixLe_neg (T.prefixLe_teich' s 1 le_rfl)
    have h := T.norm_coeff_add_sub_le 1 (norm_nonneg s) hs1.le hx hy 1 le_rfl
    rw [Real.one_rpow, one_mul, ← sub_eq_add_neg] at h
    obtain ⟨ht0, -⟩ := coeffHolderExp_pos_le_one (p := p) 1
    have hlt : ‖s‖ ^ coeffHolderExp p 1 < 1 := Real.rpow_lt_one (norm_nonneg _) hs1 ht0
    have e1 : ‖T.coeff (ξ : Γ) 1‖ = 1 := hξ.norm_coeff_one
    rw [coe_movePt]
    have := ultra_norm_sub_eq_left (a := T.coeff (ξ : Γ) 1)
      (b := T.coeff (ξ : Γ) 1 - T.coeff ((ξ : Γ) - T.teich s) 1) (by
        rw [norm_sub_rev, e1]; exact h.trans_lt hlt)
    rw [sub_sub_cancel, e1] at this
    exact this
end Move
section Step
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ < ρ0)
end Step
end TeichLift
end GroundTheory.PAdicHodge



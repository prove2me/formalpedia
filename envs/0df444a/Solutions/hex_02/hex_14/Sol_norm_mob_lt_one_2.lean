-- Prove2me | solution 2 for norm_mob_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:50.671415+00:00
-- url     : https://prove2.me/submissions/9adcc56f-8e34-4f3c-9e09-59aa2f7b0519

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8f.hex_b3.Thm_mob_denom_ne_zero
public import Theorems.hex_5a.hex_0c.Thm_normSq_identity

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric
theorem _root_.solution {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  have hd := mob_denom_ne_zero ha hz
  unfold mob
  rw [norm_div, div_lt_one (norm_pos_iff.2 hd)]
  have hid := normSq_identity a z
  have ha2 : normSq a < 1 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hz2 : normSq z < 1 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have : normSq (z - a) < normSq (1 - (starRingEnd ℂ) a * z) := by
    nlinarith [mul_pos (sub_pos.2 ha2) (sub_pos.2 hz2)]
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at this
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - (starRingEnd ℂ) a * z)]

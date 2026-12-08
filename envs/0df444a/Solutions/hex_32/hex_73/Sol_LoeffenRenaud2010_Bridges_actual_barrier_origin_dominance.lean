-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_barrier_origin_dominance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:55:02.114623+00:00
-- url     : https://prove2.me/submissions/120009a9-67f8-46b3-a6be-cab1390f8bf8

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K b : ℝ) (hb : 0 ≤ b) (h0 : 0 ≤ W 0)
    (hMax : LoeffenRenaud2010.F W q m S K 0 ≤ LoeffenRenaud2010.F W q m S K b)
    (hc : W 0=0 ∨ 0 ≤ LoeffenRenaud2010.F W q m S K 0) :
    S ≤ LoeffenRenaud2010.barrierValue W q m S K b 0 := by
  simp only [LoeffenRenaud2010.barrierValue,lt_self_iff_false,if_false,if_pos hb,
    LoeffenRenaud2010.base,intervalIntegral.integral_same,add_zero]
  rcases hc with hw|hf
  · rw [hw,mul_zero,add_zero]
  · exact le_add_of_nonneg_right (mul_nonneg (hf.trans hMax) h0)

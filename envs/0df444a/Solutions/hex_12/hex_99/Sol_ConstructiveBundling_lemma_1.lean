-- Prove2me | solution 1 for ConstructiveBundling.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:58:55.893103+00:00
-- url     : https://prove2.me/submissions/4541532c-0e40-4cac-bcc7-618f15773196

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions

open ConstructiveBundling

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v)
    (hA1ii : Assumption1ii tlo thi v) (b b' : Bundle n)
    (hlo : virtualValue tlo thi f v b tlo < virtualValue tlo thi f v b' tlo)
    (hhi : virtualValue tlo thi f v b' thi < virtualValue tlo thi f v b thi) :
    MonotoneOn (fun t => v b t - v b' t) (typeSpace tlo thi) := by
  rcases hA1ii b b' with h | h
  · exact h
  have hl : tlo ∈ typeSpace tlo thi := Set.left_mem_Icc.mpr hS.1.1.le
  have hu : thi ∈ typeSpace tlo thi := Set.right_mem_Icc.mpr hS.1.1.le
  have hd : derivWithin (v b - v b') (typeSpace tlo thi) tlo ≤ 0 := h.derivWithin_nonpos
  rw [derivWithin_sub ((hS.2.1.2 b).differentiableOn one_ne_zero tlo hl)
    ((hS.2.1.2 b').differentiableOn one_ne_zero tlo hl)] at hd
  have hp := mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr (hS.1.2.2.1 tlo hl)).le hd
  have hF : cdf tlo f thi = 1 := hS.1.2.2.2
  simp [virtualValue, hF] at hhi
  simp only [virtualValue, cdf, intervalIntegral.integral_same, sub_zero] at hlo
  have hv := h hl hu hS.1.1.le
  dsimp only at hv
  exfalso
  linarith

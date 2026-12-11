-- Prove2me | solution 1 for GKSLClosureThermalRicci.heat_bath_d3_global_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:04:37.664452+00:00
-- url     : https://prove2.me/submissions/06483462-46c2-4331-ade3-b091feaf8978

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0
import Theorems.hex_08.hex_cd.Thm_GKSLClosureThermalRicci_S_hb_pos

open GKSLClosureThermalRicci

theorem solution (p0 p1 p2 : Int)
    (hp0 : 0 < p0) (hp1 : 0 < p1) (hp2 : 0 < p2) (h01 : p1 ≤ p0) :
    (N_hb p1 p0 p2 - N_hb p0 p1 p2 = 2 * (p0 - p1) * S_hb p0 p1 p2) ∧
    (0 < S_hb p0 p1 p2) ∧
    (N_hb p0 p1 p2 ≤ N_hb p1 p0 p2) := by
  have heq : N_hb p1 p0 p2 - N_hb p0 p1 p2 = 2 * (p0 - p1) * S_hb p0 p1 p2 := by
    simp only [N_hb, S_hb]; grind
  have hS : 0 < S_hb p0 p1 p2 := S_hb_pos p0 p1 p2 hp0 hp1 hp2
  have hprod : 0 ≤ 2 * (p0 - p1) * S_hb p0 p1 p2 := Int.mul_nonneg (by omega) (by omega)
  exact ⟨heq, hS, by omega⟩

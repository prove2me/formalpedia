-- Prove2me | solution 1 for GKSLClosureThermalRicci.S_hb_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:04:26.199133+00:00
-- url     : https://prove2.me/submissions/16874e97-bd6f-4923-9531-88e1e90c4da4

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (p0 p1 p2 : Int) (hp0 : 0 < p0) (hp1 : 0 < p1) (hp2 : 0 < p2) :
    0 < S_hb p0 p1 p2 := by
  simp only [S_hb]
  have h00 : 0 < p0 * p0 := Int.mul_pos hp0 hp0
  have h11 : 0 < p1 * p1 := Int.mul_pos hp1 hp1
  have h22 : 0 < p2 * p2 := Int.mul_pos hp2 hp2
  have h12 : 0 < p1 * p2 := Int.mul_pos hp1 hp2
  have h01 : 0 < p0 * p1 := Int.mul_pos hp0 hp1
  have t1 : 0 < (p0 * p0) * (p1 * p1) := Int.mul_pos h00 h11
  have t2 : 0 < (p0 * p0) * (p1 * p2) := Int.mul_pos h00 h12
  have t3 : 0 < (p0 * p0) * (p2 * p2) := Int.mul_pos h00 h22
  have t4 : 0 < p0 * (p1 * p1) * p2 := Int.mul_pos (Int.mul_pos hp0 h11) hp2
  have t5 : 0 < (p0 * p1) * (p2 * p2) := Int.mul_pos h01 h22
  have t6 : 0 < (p1 * p1) * (p2 * p2) := Int.mul_pos h11 h22
  omega

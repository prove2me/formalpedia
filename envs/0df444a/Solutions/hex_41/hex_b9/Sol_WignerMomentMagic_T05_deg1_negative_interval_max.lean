-- Prove2me | solution 1 for WignerMomentMagic.T05_deg1_negative_interval_max
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:51:26.53214+00:00
-- url     : https://prove2.me/submissions/14e248b3-3a90-4edc-b6e8-afea0dd8750a

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (l R x : Int) (hl : 0 ≤ l) (hR : -R ≤ x) (hx : x ≤ 0) :
    evalPoly [-l, 1] x * evalPoly [-l, 1] x ≤ (l + R) * (l + R) := by
  simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.mul_one]
  have h1 : 0 ≤ l + R + (-l + x) := by omega
  have h2 : 0 ≤ l + R - (-l + x) := by omega
  have hprod := Int.mul_nonneg h1 h2
  have hid : (l + R + (-l + x)) * (l + R - (-l + x)) = (l + R) * (l + R) - (-l + x) * (-l + x) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (-l + x) (l + R)]
    omega
  rw [hid] at hprod
  omega

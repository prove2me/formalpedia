-- Prove2me | solution 2 for HarmonicFrameUncertainty.babel_rnsp_stability_algebra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:46:57.787641+00:00
-- url     : https://prove2.me/submissions/dca9cf53-b98e-45d8-ab42-8ebf79146434

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (D g hS hSc tail tauEta : Int)
    (hg : 0 ≤ g) (hlt : g < D)
    (hrnsp : D * hS ≤ g * hSc + 2 * D * tauEta)
    (hcone : hSc ≤ hS + 2 * tail) :
    (D - g) * (hS + hSc) ≤ 2 * (D + g) * tail + 4 * D * tauEta := by
  have hD : 0 ≤ D := Int.le_trans hg (Int.le_of_lt hlt)
  have h1 : g * (hSc - 2 * tail) ≤ g * hS := Int.mul_le_mul_of_nonneg_left (by omega) hg
  have h2 : D * hSc ≤ D * (hS + 2 * tail) := Int.mul_le_mul_of_nonneg_left hcone hD
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *
  have k : D * (tauEta * 4) = D * (tauEta * 2) + D * (tauEta * 2) := by
    rw [← Int.mul_add]; congr 1; omega
  omega

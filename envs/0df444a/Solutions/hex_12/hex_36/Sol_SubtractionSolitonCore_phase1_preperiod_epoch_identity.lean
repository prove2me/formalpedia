-- Prove2me | solution 1 for SubtractionSolitonCore.phase1_preperiod_epoch_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:54:42.956593+00:00
-- url     : https://prove2.me/submissions/ca686e2d-991a-4448-ad03-b480676edad2

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
import Theorems.hex_7c.hex_eb.Thm_SubtractionSolitonCore_diff_sq_2k

open SubtractionSolitonCore

theorem solution (k q r : Int) :
    let d := 2 * k - 1
    let m := q * (2 * k + 1) + r
    let s_last := (r - 1) * (m + 1) - 1
    s_last * d + 2 * (r - 2) = phase1PreperiodP k q r := by
  dsimp only [phase1PreperiodP]
  have h2 : ((r - 1) * (q * (2 * k + 1) + r + 1) - 1) * (2 * k - 1) =
            (r - 1) * q * ((2 * k + 1) * (2 * k - 1)) + ((r - 1) * (r + 1) - 1) * (2 * k - 1) := by
    have ha : (r - 1) * (q * (2 * k + 1) + r + 1) - 1 =
              (r - 1) * (q * (2 * k + 1)) + ((r - 1) * (r + 1) - 1) := by
      have hb : q * (2 * k + 1) + r + 1 = q * (2 * k + 1) + (r + 1) := by omega
      rw [hb, Int.mul_add]; omega
    rw [ha, Int.add_mul]
    have hc : (r - 1) * (q * (2 * k + 1)) * (2 * k - 1) =
              (r - 1) * q * ((2 * k + 1) * (2 * k - 1)) := by
      rw [← Int.mul_assoc (r - 1) q (2 * k + 1), Int.mul_assoc ((r - 1) * q) (2 * k + 1) (2 * k - 1)]
    rw [hc]
  have h3 : (r - 1) * (r + 1) - 1 = r * r - 2 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  rw [h2, diff_sq_2k k, h3]

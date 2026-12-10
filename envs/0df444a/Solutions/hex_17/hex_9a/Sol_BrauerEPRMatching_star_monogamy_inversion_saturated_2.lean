-- Prove2me | solution 2 for BrauerEPRMatching.star_monogamy_inversion_saturated
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:03:51.529837+00:00
-- url     : https://prove2.me/submissions/ac07b6a4-3428-44fa-a45b-8332d48abdac

theorem solution (d k : Int) (hd : 3 ≤ d) (hk : d ≤ k) :
    2 * (k + d - 1) < d * (k + d - 1) := by
  have hpos : 0 < k + d - 1 := by omega
  have hd2 : 0 < d - 2 := by omega
  have hmul : 0 < (d - 2) * (k + d - 1) := Int.mul_pos hd2 hpos
  rw [Int.sub_mul] at hmul
  omega

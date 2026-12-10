-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.het_exceeds_10p99x_landauer_all_eta
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:13:34.416812+00:00
-- url     : https://prove2.me/submissions/0b5b2e42-b87e-4888-87b2-1f59089068d4

theorem solution (e_phot kbt ln2 : Int)
    (hln2 : 0 < ln2) (hratio : 1099 * kbt < 100 * e_phot) :
    1099 * (kbt * ln2) < 100 * (e_phot * ln2) := by
  have hm := Int.mul_lt_mul_of_pos_right hratio hln2
  have hL : 1099 * kbt * ln2 = 1099 * (kbt * ln2) := by ac_rfl
  have hR : 100 * e_phot * ln2 = 100 * (e_phot * ln2) := by ac_rfl
  omega

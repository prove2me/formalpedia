-- Prove2me | solution 1 for MitoCristaeConfinementCert.collective_density_dilution_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:41:24.076086+00:00
-- url     : https://prove2.me/submissions/dc67a866-86f5-4e01-916e-ea110d012c82

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (c rho k : Int)
    (hc : 0 < c) (hrho : 0 < rho) (hk : 2 <= k) :
    c * rho < k * (c * rho) /\
    4 * (c * rho) < 4 * (k * (c * rho)) := by
  have hpos : 0 < c * rho := Int.mul_pos hc hrho
  have h1 : 1 * (c * rho) < k * (c * rho) := Int.mul_lt_mul_of_pos_right (by omega) hpos
  rw [Int.one_mul] at h1
  exact ⟨h1, by omega⟩

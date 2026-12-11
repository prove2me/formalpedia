-- Prove2me | solution 2 for QuantumImmunology.T36_mimicry_supercritical_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:01:11.317597+00:00
-- url     : https://prove2.me/submissions/d37b181a-2621-44bc-92f9-5e0e9aafc9ec

import Theorems.hex_6a.hex_01.Thm_QuantumImmunology_T31_mimicry_peak_discriminant

open QuantumImmunology

theorem solution (r S : Int) (hr : 0 < r) (hlt : r < S) :
    0 < S * S - r * r := by
  exact (T31_mimicry_peak_discriminant r S hr hlt).2

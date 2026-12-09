-- Prove2me | solution 1 for ProperDelayMajorization.stability_psd_frobenius_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:21:25.285047+00:00
-- url     : https://prove2.me/submissions/6ccdd705-2e93-4a63-bef2-a4dd0146f502

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM
import Theorems.hex_e6.hex_13.Thm_ProperDelayMajorization_stability_psd_exact_identity

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution {a c s : Int} (hdet : 0 ≤ a * c - s * s) :
    (a - s) * (a - s) + (c - s) * (c - s) ≤ (a + c) * (a + c - 2 * s) := by
  have hid := stability_psd_exact_identity a c s
  omega

-- Prove2me | solution 1 for Airr_86VV0F.OV97.spectral_pair_kernel_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:37:44.755428+00:00
-- url     : https://prove2.me/submissions/b120dcd3-75d9-4bef-8318-6f8f3a861d4d

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_1d.hex_b1.Thm_Airr_86VV0F_OV97_sq_nonneg

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a - b) * (a - b) * (a + b) :=
  Int.mul_nonneg (sq_nonneg (a - b)) (Int.add_nonneg ha hb)

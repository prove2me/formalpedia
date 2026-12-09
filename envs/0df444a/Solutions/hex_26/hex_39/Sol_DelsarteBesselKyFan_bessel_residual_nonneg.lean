-- Prove2me | solution 1 for DelsarteBesselKyFan.bessel_residual_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:19:57.901114+00:00
-- url     : https://prove2.me/submissions/2988b4ce-0fc9-4304-aefb-070434676442

import Definitions.hex_09.hex_db.Def_DelsarteBesselKyFanCore_9X9RAH
import Theorems.hex_a5.hex_a4.Thm_DelsarteBesselKyFan_sq_nonneg_int

open DelsarteBesselKyFan

theorem solution (W S0 S1 : Int) :
    ∀ xs : List (Int × Int), 0 ≤ besselResidual W S0 S1 xs
  | [] => by dsimp [besselResidual]; omega
  | (c, y) :: xs => by
    have ih := solution W S0 S1 xs
    have hsq := sq_nonneg_int (W - S0 * c - S1 * y)
    dsimp [besselResidual]
    omega

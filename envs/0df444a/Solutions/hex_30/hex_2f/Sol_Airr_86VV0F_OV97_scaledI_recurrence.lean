-- Prove2me | solution 1 for Airr_86VV0F.OV97.scaledI_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:27:34.206115+00:00
-- url     : https://prove2.me/submissions/7bbdf75a-58e1-4a47-ada5-246af4326528

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Int) (m : Nat) :
    scaledI n (m + 1) = n ^ (m + 1) - ((m + 1 : Nat) : Int) * scaledI n m := by
  rfl

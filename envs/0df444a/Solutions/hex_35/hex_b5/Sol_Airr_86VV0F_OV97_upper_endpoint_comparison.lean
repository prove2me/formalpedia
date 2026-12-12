-- Prove2me | solution 1 for Airr_86VV0F.OV97.upper_endpoint_comparison
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:39:27.227956+00:00
-- url     : https://prove2.me/submissions/96274a14-76bd-4587-a0ed-9a75d05139c4

import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Int) :
    (4 * n - 1) * denU n (n - 2) - 8 * (n - 1) * numU n (n - 2) = n - 10 := by
  unfold denU numU
  ring

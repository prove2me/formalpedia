-- Prove2me | solution 2 for Airr_86VV0F.OV97.scaledI_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:44:09.779296+00:00
-- url     : https://prove2.me/submissions/be00b17f-97ec-451a-8e1f-068f9b361b45

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Int) (m : Nat) :
    scaledI n (m + 1) = n ^ (m + 1) - ((m + 1 : Nat) : Int) * scaledI n m := rfl

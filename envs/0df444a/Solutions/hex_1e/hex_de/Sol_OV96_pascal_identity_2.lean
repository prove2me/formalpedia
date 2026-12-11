-- Prove2me | solution 2 for OV96.pascal_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:16:42.300439+00:00
-- url     : https://prove2.me/submissions/0bf16a5c-db29-4535-a5d1-47176a7650d8

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

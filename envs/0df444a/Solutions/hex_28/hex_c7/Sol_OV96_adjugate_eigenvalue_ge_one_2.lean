-- Prove2me | solution 2 for OV96.adjugate_eigenvalue_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:15:22.801291+00:00
-- url     : https://prove2.me/submissions/8013131f-541a-45dc-9bb5-7f3198281889

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Theorems.hex_a4.hex_a0.Thm_OV96_allGeOne_eraseAt
import Theorems.hex_d3.hex_f8.Thm_OV96_prodList_ge_one

open OV96

theorem solution (k : Nat) (xs : List Int) (h : allGeOne xs) :
    1 ≤ prodList (eraseAt k xs) :=
  prodList_ge_one (eraseAt k xs) (allGeOne_eraseAt k xs h)

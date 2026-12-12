-- Prove2me | solution 2 for Airr_86VV0F.OV97.obstruction_val_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:42:51.820783+00:00
-- url     : https://prove2.me/submissions/01687188-49a3-4d65-ab1e-a3d282433f8c

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_69.hex_65.Thm_Airr_86VV0F_OV97_fact_pos

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (m mult : Nat) (hm : 0 < m) (hmult : 0 < mult) :
    -((4 * m : Int) * (fact (4 * m) : Int) * (mult : Int)) < 0 := by
  have hprod : 0 < (4 * m) * fact (4 * m) * mult :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm) (fact_pos (4 * m))) hmult
  have hpos : (0 : Int) < ((4 * m : Int) * (fact (4 * m) : Int) * (mult : Int)) := by exact_mod_cast hprod
  omega

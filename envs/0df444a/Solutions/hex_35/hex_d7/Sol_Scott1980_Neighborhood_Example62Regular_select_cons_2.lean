-- Prove2me | solution 2 for Scott1980.Neighborhood.Example62Regular.select_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:15:01.462114+00:00
-- url     : https://prove2.me/submissions/6e1b7e7b-0ba9-4d90-a27f-d1a87fdc04ac

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
theorem solution (a : Tree n) (i : Fin n) (σ : List (Fin n)) :
    select a (i :: σ) = select (child a i) σ := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

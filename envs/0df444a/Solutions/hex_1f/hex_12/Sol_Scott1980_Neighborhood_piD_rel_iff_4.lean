-- Prove2me | solution 4 for Scott1980.Neighborhood.piD_rel_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:06:53.873945+00:00
-- url     : https://prove2.me/submissions/2e5c87b8-1b25-4755-9a20-0c3cf1863d9c

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
theorem solution (d : ApproximableMap U U) {X W : Set (ApproximableMap U U)} :
    (piD d).rel X W ↔ ∃ hX : (funSpace U U).mem X, (funSpace U U).mem W ∧
      gSection (piDUncurried d) hX ∈ W := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold funSpace; try unfold mem; try unfold gSection; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)

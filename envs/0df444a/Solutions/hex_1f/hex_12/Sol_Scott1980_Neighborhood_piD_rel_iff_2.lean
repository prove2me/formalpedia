-- Prove2me | solution 2 for Scott1980.Neighborhood.piD_rel_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:27:51.361215+00:00
-- url     : https://prove2.me/submissions/26ab63b0-e8b5-48fd-a631-c69993e818eb

import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Mathlib.Tactic

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
theorem _root_.solution (d : ApproximableMap U U) {X W : Set (ApproximableMap U U)} :
    (piD d).rel X W ↔ ∃ hX : (funSpace U U).mem X, (funSpace U U).mem W ∧
      gSection (piDUncurried d) hX ∈ W  := by
  intros
  rfl


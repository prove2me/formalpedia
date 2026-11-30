-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise422.genOp_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:23.889434+00:00
-- url     : https://prove2.me/submissions/88a4f2c7-c4d2-44f5-b343-0374ccd7d979

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
import Definitions.hex_d2.hex_c6.Def_Scott1980_Neighborhood_Exercise422

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise422
open Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {M : Type*} (zero : M) (succ : M → M)
namespace Scott1980.Neighborhood.Exercise422
theorem _root_.solution : Monotone (genOp zero succ) := by
  intro x y hxy z hz
  rcases hz with hz | ⟨a, ha, rfl⟩
  · exact Or.inl hz
  · exact Or.inr ⟨a, hxy ha, rfl⟩
end Scott1980.Neighborhood.Exercise422

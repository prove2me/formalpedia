-- Prove2me | solution 1 for Scott1980.Neighborhood.Example24.runMap_toElementMap_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:29:49.286243+00:00
-- url     : https://prove2.me/submissions/11cfa0cc-92bb-427f-a892-474f8133dd97

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
import Theorems.hex_f6.hex_3f.Thm_Scott1980_Neighborhood_Example24_runMap_rel_cone

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Example24
theorem _root_.solution (x : B.Element) (Y : Set Str) :
    (runMap.toElementMap x).mem Y ↔ ∃ τ, x.mem (cone τ) ∧ B.mem Y ∧ cone (out τ) ⊆ Y := by
  constructor
  · rintro ⟨X, hX, hrel⟩
    obtain ⟨τ, rfl⟩ := x.sub hX
    exact ⟨τ, hX, (runMap_rel_cone τ Y).mp hrel⟩
  · rintro ⟨τ, hτ, hYmem, hsub⟩
    exact ⟨cone τ, hτ, (runMap_rel_cone τ Y).mpr ⟨hYmem, hsub⟩⟩
end Scott1980.Neighborhood.Example24

-- Prove2me | solution 1 for Scott1980.Neighborhood.idxSet_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:10:22.595142+00:00
-- url     : https://prove2.me/submissions/b9a1b147-9ad9-47ae-9b43-fcd766b67347

import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Data.Countable.Defs
import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (e : ℕ → Set α)
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) : (idxSet e n).Nonempty := ⟨n, self_mem_idxSet e n⟩
end Scott1980.Neighborhood

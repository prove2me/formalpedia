-- Prove2me | solution 1 for Scott1980.Neighborhood.isomorphic_DprimeU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:46.04203+00:00
-- url     : https://prove2.me/submissions/d8210040-8a6c-42a1-9f24-a58252ca9e46

import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Data.Countable.Defs
import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (D : NeighborhoodSystem α) (e : ℕ → Set α)
  (hcover : ∀ S, D.mem S ↔ ∃ n, S = e n) (he0 : e 0 = D.master)
namespace Scott1980.Neighborhood
theorem _root_.solution : D ≅ᴰ DprimeU D e hcover he0 := ⟨domainIso D e hcover he0⟩
end Scott1980.Neighborhood

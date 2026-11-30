-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise629.injI_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:49:49.32561+00:00
-- url     : https://prove2.me/submissions/4a657e99-8c34-4caf-8f56-24a932accd9c

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Basic
import Definitions.hex_57.hex_7c.Def_Scott1980_Neighborhood_Exercise629

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
open Scott1980.Neighborhood.Exercise629
universe u v
variable {ι : Type u} {α : ι → Type v}
variable {D : ∀ i, NeighborhoodSystem (α i)}
namespace Scott1980.Neighborhood.Exercise629
theorem _root_.solution {i : ι} {X : Set (α i)} (hX : X.Nonempty) : (injI i X).Nonempty := by
  obtain ⟨a, ha⟩ := hX; exact ⟨some ⟨i, a⟩, some_mem_injI.mpr ha⟩
end Scott1980.Neighborhood.Exercise629

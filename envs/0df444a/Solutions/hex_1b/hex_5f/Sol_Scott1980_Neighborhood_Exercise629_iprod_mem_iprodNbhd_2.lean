-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise629.iprod_mem_iprodNbhd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:49:44.728687+00:00
-- url     : https://prove2.me/submissions/efc17c1d-2cec-4052-83e8-8e6568a564ff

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
variable [Nonempty ι]
namespace Scott1980.Neighborhood.Exercise629
theorem _root_.solution {X : ∀ i, Set (α i)} (hX : ∀ i, (D i).mem (X i))
    (hXf : FinSupp D X) : (iprod D).mem (iprodNbhd X) :=
  ⟨X, hX, hXf, rfl⟩
end Scott1980.Neighborhood.Exercise629

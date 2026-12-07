-- Prove2me | solution 2 for Scott1980.Neighborhood.mem_DAtom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:27.083362+00:00
-- url     : https://prove2.me/submissions/dd37db24-8727-4f71-b7ab-f9943bb806d0

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
theorem solution {pos neg : List ℕ} {m : ℕ} :
    m ∈ DAtom P pos neg ↔ (∀ i ∈ pos, P.X m ⊆ P.X i) ∧ (∀ j ∈ neg, ¬ P.X m ⊆ P.X j) := by 
  exact Iff.rfl

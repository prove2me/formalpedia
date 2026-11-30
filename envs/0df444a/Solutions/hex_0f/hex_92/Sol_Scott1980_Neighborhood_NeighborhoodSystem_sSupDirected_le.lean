-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.sSupDirected_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:50.97236+00:00
-- url     : https://prove2.me/submissions/8336ea94-b1b0-4686-a742-07657fa844cf

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.NeighborhoodSystem
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (V : NeighborhoodSystem α) (S : Set V.Element) (hne : S.Nonempty)
    (hdir : ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, a ≤ c ∧ b ≤ c) {y : V.Element}
    (hy : ∀ s ∈ S, s ≤ y) : V.sSupDirected S hne hdir ≤ y := by
  rintro Z ⟨s, hs, hsZ⟩
  exact hy s hs Z hsZ
end Scott1980.Neighborhood.NeighborhoodSystem

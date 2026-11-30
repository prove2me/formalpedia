-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.iUnion_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:19.238473+00:00
-- url     : https://prove2.me/submissions/5accbcfe-24ff-4239-97f6-a1d2043ebf1b

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (x : ℕ → V.Element) (hmono : Monotone x) (y : V.Element)
    (h : ∀ n, x n ≤ y) : V.iUnion x hmono ≤ y := by
  rintro X ⟨n, hn⟩
  exact h n X hn
end Scott1980.Neighborhood.NeighborhoodSystem

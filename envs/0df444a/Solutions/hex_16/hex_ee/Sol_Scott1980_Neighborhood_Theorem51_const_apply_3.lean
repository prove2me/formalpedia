-- Prove2me | solution 3 for Scott1980.Neighborhood.Theorem51.const_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:23.249703+00:00
-- url     : https://prove2.me/submissions/6efb42ef-94c2-496a-8e47-3a508cafc6a3

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_87.hex_3e.Def_Scott1980_Neighborhood_Theorem51
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem51
theorem solution (k : V₁.Element) (x : V₀.Element) :
    (constMap V₀ k).toElementMap x = k := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold constMap; try unfold toElementMap; first | rfl | simp_all | ring | omega | grind | aesop)

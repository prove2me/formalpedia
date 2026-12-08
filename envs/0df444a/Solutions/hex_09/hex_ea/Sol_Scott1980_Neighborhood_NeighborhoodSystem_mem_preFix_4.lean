-- Prove2me | solution 4 for Scott1980.Neighborhood.NeighborhoodSystem.mem_preFix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:53.552692+00:00
-- url     : https://prove2.me/submissions/a708fd9c-0c51-4a14-a8a5-c03e6465f4e6

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem
theorem solution {f : V.Element → V.Element} {x : V.Element} :
    x ∈ preFix f ↔ f x ≤ x := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold preFix; first | tauto | simp_all | grind | aesop)

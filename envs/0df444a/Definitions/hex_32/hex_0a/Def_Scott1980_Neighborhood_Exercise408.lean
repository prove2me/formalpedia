-- Prove2me | Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
-- name    : Scott1980_Neighborhood_Exercise408
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:48:52.328641+00:00
-- url     : https://prove2.me/theorems/320af490-9db0-53bf-9eea-cc1749eadecb
-- title:
--   Exercise408
-- statement:
--   Definitions and structural lemmas for Exercise408, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
namespace ApproximableMap
def supChain (s : ℕ → V.Element) (hmono : Monotone s) : V.Element :=
  NeighborhoodSystem.iSupDirected s
    (fun i j => ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩)
theorem iterElem_monotone (f : ApproximableMap V V) : Monotone f.iterElem :=
  fun _ _ hab => iterElem_mono f hab
end ApproximableMap
end Scott1980.Neighborhood



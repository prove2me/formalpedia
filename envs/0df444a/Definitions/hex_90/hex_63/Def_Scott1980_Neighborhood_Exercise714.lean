-- Prove2me | Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
-- name    : Scott1980_Neighborhood_Exercise714
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:57:24.905136+00:00
-- url     : https://prove2.me/theorems/90638395-1dcc-5bdf-8e3d-91a2fbb7d8c4
-- title:
--   Exercise714
-- statement:
--   Definitions and structural lemmas for Exercise714, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise714.lean

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise714
open NeighborhoodSystem Domain.Recursive Scott1980.Neighborhood
variable {β : Type*}
def tFun {W : NeighborhoodSystem β} (Q : ComputablePresentation W) (r : ℕ → ℕ) (n : ℕ) :
    ℕ :=
  Nat.rec (motive := fun _ => ℕ) (r 0) (fun y IH => Q.inter IH (r (y + 1))) n
end Scott1980.Neighborhood.Exercise714



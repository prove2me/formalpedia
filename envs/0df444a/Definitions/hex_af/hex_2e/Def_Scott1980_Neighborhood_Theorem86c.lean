-- Prove2me | Definitions.hex_af.hex_2e.Def_Scott1980_Neighborhood_Theorem86c
-- name    : Scott1980_Neighborhood_Theorem86c
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:07:51.622309+00:00
-- url     : https://prove2.me/theorems/af2ea09e-ed35-52ea-9bd3-336b2167cedc
-- title:
--   Theorem86c
-- statement:
--   Definitions and structural lemmas for Theorem86c, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Sub8_6
variable {α : Type*} {E : NeighborhoodSystem α}
section SubComputable
variable (P : ComputablePresentation E) (gN : ℕ → ℕ)
  (hgN : ∀ c, gN c = 1 ↔
    (stepFun (funListOf P P (decodeList c)) : Set (ApproximableMap E E)).Nonempty)
end SubComputable
end Scott1980.Neighborhood



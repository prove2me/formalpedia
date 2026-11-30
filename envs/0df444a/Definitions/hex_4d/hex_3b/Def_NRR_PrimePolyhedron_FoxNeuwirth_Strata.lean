-- Prove2me | Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_Strata
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:15:26.139807+00:00
-- url     : https://prove2.me/theorems/4d3bd9ad-de3b-5870-b2c2-bbf7a035c394
-- title:
--   Strata
-- statement:
--   Definitions and structural lemmas for Strata, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Strata.lean

import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
set_option autoImplicit true
namespace NRR
variable {p : ℕ}
namespace BarredPermutation
def InStratum (c : BarredPermutation p) (s : Config p) : Prop :=
  ∀ i j, (c.rank i).1 < (c.rank j).1 →
    if c.SameBlock i j then
      s.pts i 0 = s.pts j 0 ∧ s.pts i 1 < s.pts j 1
    else
      s.pts i 0 < s.pts j 0
end BarredPermutation
end NRR



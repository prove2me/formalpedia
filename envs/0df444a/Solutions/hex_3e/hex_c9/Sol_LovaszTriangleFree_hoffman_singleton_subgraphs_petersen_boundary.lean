-- Prove2me | solution 1 for LovaszTriangleFree.hoffman_singleton_subgraphs_petersen_boundary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:46:56.67246+00:00
-- url     : https://prove2.me/submissions/48323475-a308-4995-9b1a-4e61297b84c7

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (n d k eD : Nat)
    (_h1 : 2 * eD ≤ 2 * d * k)
    (h2 : 2 * d * k - 2 * eD ≤ n * d) :
    (n * d - (2 * d * k - 2 * eD) + (2 * d * k - 2 * eD) = n * d) ∧
    (50 * 7 - (2 * 7 * 10 - 2 * 15) = 40 * 6) := by
  omega

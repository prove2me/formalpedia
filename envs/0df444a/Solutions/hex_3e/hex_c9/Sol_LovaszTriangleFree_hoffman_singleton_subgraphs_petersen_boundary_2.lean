-- Prove2me | solution 2 for LovaszTriangleFree.hoffman_singleton_subgraphs_petersen_boundary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:47:26.861498+00:00
-- url     : https://prove2.me/submissions/77aeab20-4b64-4631-9370-74e54242b17f

import Mathlib
import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

theorem solution (n d k eD : Nat)
    (_h1 : 2 * eD ≤ 2 * d * k)
    (h2 : 2 * d * k - 2 * eD ≤ n * d) :
    (n * d - (2 * d * k - 2 * eD) + (2 * d * k - 2 * eD) = n * d) ∧
    (50 * 7 - (2 * 7 * 10 - 2 * 15) = 40 * 6) := by
  refine ⟨by omega, by norm_num⟩

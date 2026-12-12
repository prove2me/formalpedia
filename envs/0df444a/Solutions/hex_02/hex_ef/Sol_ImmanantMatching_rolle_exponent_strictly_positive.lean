-- Prove2me | solution 1 for ImmanantMatching.rolle_exponent_strictly_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:54:29.821261+00:00
-- url     : https://prove2.me/submissions/17fac0a5-a48b-49fc-93ea-7bec98d4aa69

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Theorems.hex_e5.hex_a9.Thm_ImmanantMatching_exact_jacobi_index_identity

open ImmanantMatching

theorem solution (s w j : Nat) (hs : s ≥ 1) (hj : j < jacobiIndex s) :
    twoB2 s w ≥ 2 * w + 2 * j + 2 * s + 1 := by
  have hid := exact_jacobi_index_identity s w hs
  omega

-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_pell_conic_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:21:12.835871+00:00
-- url     : https://prove2.me/submissions/6d6a0d89-b8f0-4ae0-9a6e-290cb79918ff

import Mathlib
theorem solution (m k : Nat) :
    (4 + 5 * k * k = (m + 4) * (m + 4) → 5 * (m + 2) * (m + 6) = (5 * k) * (5 * k)) ∧
    (4 + 15 * k * k = (m + 4) * (m + 4) → 15 * (m + 2) * (m + 6) = (15 * k) * (15 * k)) := by
  constructor <;> intro h <;> nlinarith [h]

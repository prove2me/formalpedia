-- Prove2me | solution 2 for SLkWildCore.v5_three_shifts_cover_Z5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:21:38.060675+00:00
-- url     : https://prove2.me/submissions/9234056c-641c-486d-a8ba-e7fa64288862

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (r : Nat) :
    let d := r % 5
    (d = 0 ∨ d = 2) ∨ ((d + 4) % 5 = 0 ∨ (d + 4) % 5 = 2) ∨ ((d + 3) % 5 = 0 ∨ (d + 3) % 5 = 2) := by
  omega

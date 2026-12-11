-- Prove2me | solution 1 for PathJoinMonoid.T08_M13_exact_four_idempotents
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:30:13.024642+00:00
-- url     : https://prove2.me/submissions/a6035f06-53db-4e55-be22-593a6798b2fc

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    (M13.filter (fun x => mul x x == x)) =
      [⟨1, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩] := by
  rfl

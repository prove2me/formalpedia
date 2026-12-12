-- Prove2me | solution 1 for ConvexBodyAffineGeometry.fact_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:51:22.887588+00:00
-- url     : https://prove2.me/submissions/c90ae3db-1682-4b52-92ca-7f9948cd3329

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (by omega) (solution n)

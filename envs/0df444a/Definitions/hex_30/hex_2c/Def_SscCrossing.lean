-- Prove2me | Definitions.hex_30.hex_2c.Def_SscCrossing
-- name    : SscCrossing
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:17.774648+00:00
-- url     : https://prove2.me/theorems/302ce7db-18a8-581f-a716-8b7e18eaff35
-- title:
--   Crossing Cauchy entries and tile coefficients
-- statement:
--   The omitted linear factor of the locally shifted grid and the coefficient shared by all column positions of one tile, normalized by its odd denominator.

import Definitions.hex_8b.hex_82.Def_SscGridKernel
import Mathlib.RingTheory.Nilpotent.Basic

namespace Ssc.D1

/-- The omitted linear factor of a kernel whose argument is the grid shift at t. -/
noncomputable def gridFactor {a : ℕ} (t r : Grid a) : Polynomial ℚ :=
  Polynomial.C ((t.val:ℚ) - r.val) + Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X

/-- Coefficient shared by all columns with tile indices j in a crossing row.
The odd part of the tile denominator is d, and its removed valuation is v. -/
noncomputable def tileCoefficient {R : Type*} [CommRing R]
    (a i v : ℕ) (d : ℤ) (z onDiagonal : R) (b : ℕ) : R :=
  let u := Ring.inverse ((d:R) + 2^(a+1-v)*z)
  (2^(a+1-v)*z*onDiagonal*u) * (2^(i+1-v)*u)^b

end Ssc.D1



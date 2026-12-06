-- Prove2me | Definitions.hex_b5.hex_70.Def_SscGrid
-- name    : SscGrid
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.775906+00:00
-- url     : https://prove2.me/theorems/b570b62a-b8d6-5d10-86bf-a97cde9cb552
-- title:
--   Dyadic grid content and locally shifted integer polynomials
-- statement:
--   A complete power-of-two residue grid indexes the linear factors of the shifted Cauchy entries. The common dyadic content and the signed derivative are ordinary integers.

import Definitions.hex_3c.hex_0b.Def_SscDeformation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.BigOperators

namespace Ssc.D1

/-- Represent the consecutive integer grid modulo its power-of-two length. Translating all
integer representatives by the same center leaves every difference unchanged. -/
abbrev Grid (a : ℕ) := ZMod (2^(a+1))

def dyadicContent {a : ℕ} (z : Grid a) : ℤ := Nat.gcd z.val (2^(a+1))

def commonContent (a : ℕ) : ℤ :=
  (Finset.univ.erase (0 : Grid a)).prod dyadicContent

noncomputable def shiftedNumerator {a : ℕ} (t r : Grid a) : Polynomial ℤ :=
  (Finset.univ.erase r).prod (fun q =>
    Polynomial.C ((t.val : ℤ) - q.val) + Polynomial.C ((2^(a+1):ℕ):ℤ) * Polynomial.X)

def derivativeAt {a : ℕ} (t : Grid a) : ℤ :=
  (Finset.univ.erase t).prod (fun q => (t.val:ℤ) - q.val)

/-- The locally shifted rational Cauchy entry with normalization at the grid node b. -/
noncomputable def shiftedWeight {a : ℕ} (b t r : Grid a) : Polynomial ℚ :=
  Polynomial.C ((derivativeAt b : ℚ)⁻¹) *
    (shiftedNumerator t r).map (Int.castRingHom ℚ)

end Ssc.D1



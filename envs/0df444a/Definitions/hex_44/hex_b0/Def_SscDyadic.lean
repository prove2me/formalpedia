-- Prove2me | Definitions.hex_44.hex_b0.Def_SscDyadic
-- name    : SscDyadic
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:32.593691+00:00
-- url     : https://prove2.me/theorems/44b0ec84-1ebf-5ada-8b97-0452789f9eb8
-- title:
--   Two-adic grid levels and normalized Hermite weight at zero
-- statement:
--   The dyadic level of a nonzero residue is the valuation of an integer representative. Normalized interpolation weights use integer representatives so that the centered grid is supported.

import Definitions.hex_b5.hex_70.Def_SscGrid
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Data.Int.ModEq

namespace Ssc.D1

def gridLevel {a : ℕ} (z : Grid a) : ℕ := padicValNat 2 z.val

def gridShell (a j : ℕ) : Finset (Grid a) :=
  (Finset.univ.erase 0).filter (fun z => gridLevel z = j)

/-- Evaluate the normalized Hermite weight at zero. The lift may be the centered
integer representative of the residue, as on the manuscript's grid. -/
def gridWeight {a : ℕ} (rep : Grid a → ℤ) (u h : ℕ) (t : Grid a) : ℚ :=
  ((Finset.univ.erase 0).erase t).prod (fun q =>
    (-(rep q:ℚ)/((rep t:ℚ)-(rep q:ℚ)))^(h*(u-gridLevel q)))

end Ssc.D1



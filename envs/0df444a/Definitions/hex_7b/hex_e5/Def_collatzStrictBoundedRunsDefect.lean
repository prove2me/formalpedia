-- Prove2me | Definitions.hex_7b.hex_e5.Def_collatzStrictBoundedRunsDefect
-- name    : collatzStrictBoundedRunsDefect
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T19:17:15.064429+00:00
-- url     : https://prove2.me/theorems/7be5b0f0-88d8-50fe-a11c-57d17206bd52
-- title:
--   Cyclic orbit data and the return-defect quantities
-- statement:
--   Extends the bundles `collatzStrictBoundedRuns` (letters $A,B$, guards, native starts $x\equiv 9\pmod{10}$, the guarded maps, $\mathrm{walk}$, `Successful`), `collatzStrictBoundedRunsTau`, `collatzStrictBoundedRunsEscape` (`r17Exponent` $=149/2000$), `collatzStrictBoundedRunsOrbit` (`oneOrbitCutState`, `oneOrbitOccupationConstant` $=2^{101}$), `collatzStrictBoundedRunsCycle` and `collatzStrictBoundedRunsBackward`.
--
--   * `r17Multiplier` $A\mapsto 3^7/2^{11}$, $B\mapsto 3^{10}/2^{16}$, the homogeneous slope of each guarded row.
--   * `PeriodCutoff.Cycle n`: a periodic native guarded orbit of period $n>0$ (sites and letters with $\mathrm{site}(i+1)=\mathrm{step}(\mathrm{letter}(i),\mathrm{site}(i))$), whose sites on $[0,n)$ are pairwise distinct.
--   * `returnDefectLogCorrection w x` $=\sum_{i<|w|}\log\big(1+\tfrac{7}{81 x_i}\big)$ with $x_i=\mathrm{walk}(w_{<i},x)$; `returnDefectLogMultiplier w` $=\sum_{a\in w}\log$ `r17Multiplier` $a$; `returnDefectConstant` $=\tfrac{7}{81}\cdot 4\cdot 2^{101}$.
--
--   All names live in the namespace `StrictBoundedRuns`.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR10.lean, sha256 0447066a89fcb97baa0c7c18cdc77eaba613a84ad96afb0c11f18bb5538f32df. Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c9.hex_6b.Def_collatzStrictBoundedRunsBackward

noncomputable section

namespace StrictBoundedRuns

def r17Multiplier : Letter → ℝ
  | .A => 2187 / 2048
  | .B => 59049 / 65536

namespace PeriodCutoff

/-- Least-period cyclic orbit data. Only site periodicity is needed; guard
determinism would imply letter periodicity. Distinctness is on [0,n), not
[0,n], which would erroneously include the duplicated endpoint. -/
structure Cycle (n : ℕ) where
  pos : 0 < n
  site : ℕ → ℕ
  letter : ℕ → Letter
  periodic : ∀ i, site (i + n) = site i
  native : ∀ i, Native (site i)
  guard : ∀ i, Guard (letter i) (site i)
  advance : ∀ i, site (i + 1) = step (letter i) (site i)
  distinct : ∀ i, i < n → ∀ j, j < n → site i = site j → i = j

end PeriodCutoff

open scoped BigOperators

def returnDefectLogCorrection (w : List Letter) (x : ℕ) : ℝ :=
  ∑ i ∈ Finset.range w.length,
    Real.log (1 + (7 : ℝ) / 81 / (oneOrbitCutState w x i : ℝ))

def returnDefectLogMultiplier : List Letter → ℝ
  | [] => 0
  | a :: w => Real.log (r17Multiplier a) + returnDefectLogMultiplier w

def returnDefectConstant : ℝ :=
  (7 : ℝ) / 81 * (4 * oneOrbitOccupationConstant)

end StrictBoundedRuns

end



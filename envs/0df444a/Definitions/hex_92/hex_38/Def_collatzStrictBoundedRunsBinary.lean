-- Prove2me | Definitions.hex_92.hex_38.Def_collatzStrictBoundedRunsBinary
-- name    : collatzStrictBoundedRunsBinary
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T21:48:18.537999+00:00
-- url     : https://prove2.me/theorems/9238265d-376e-5c9f-98d7-de03068a83b1
-- title:
--   Binary split quantities for guarded strict paths
-- statement:
--   Extends the bundles `collatzStrictBoundedRuns` (letters $A,B$, guards, the guarded maps `step`, `bitClock` $=11,16$), `collatzStrictBoundedRunsCycle` (`ternaryClock` $=7,10$) and, through `collatzStrictBoundedRunsDefect`, the earlier bundles. Names live in the namespace `StrictBoundedRuns`.
--
--   * `binaryDigitWeight n` $=s_2(n)$, the sum of the base-two digits of $n$; `binaryDigitAt x j` is bit $j$ of $x$.
--   * A moving split at bit $h$: `binaryLowPart h x` $=x \bmod 2^h$ and `binaryHighPart h x` $=\lfloor x/2^h\rfloor$ (as integers); `binaryCarry k p h y y'` $=2^k\,\mathrm{high}_h(y')-3^p\,\mathrm{high}_h(y)$.
--   * `binaryZeroWindow h x`: the sixteen bits of $x$ just below the split $h$ are zero, i.e. $x\bmod 2^h<2^{h-16}$.
--   * `binaryTopSplit r h x`: $2^{h+r}\le x<2^{h+r+1}$, so the upper limb has exactly $r+1$ bits; `binaryCleanRunCap r` $=\lfloor r/11\rfloor$.
--   * `binaryStrictPath t x a`: $x_0,\dots,x_t$ with letters $a_0,\dots,a_{t-1}$, each guard holding and $x_{i+1}=\mathrm{step}(a_i,x_i)$.
--   * `binaryCleanRow`, `binaryCleanAt`: the row at index $i$ is clean at splits $h_i,h_{i+1}$ when $2^{b_{a_i}+h_{i+1}-h_i}\mathrm{high}_{h_{i+1}}(x_{i+1})=3^{t_{a_i}}\mathrm{high}_{h_i}(x_i)$; `binaryMovingClock`, `binaryCleanIntervalClock`, `binaryCleanIntervalTernary` are the accumulated effective clocks along an interval.
--   * `binaryIndicator P` is $1$ if $P$ and $0$ otherwise; `binaryDirtyCount t x a h` counts the indices $i<t$ whose row is not clean.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR11.lean, sha256 745375b2144baaa62710f7efb11a0704fc368e08a9379325699e1bde9de8d854. Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_7b.hex_e5.Def_collatzStrictBoundedRunsDefect

noncomputable section

namespace StrictBoundedRuns

open scoped BigOperators

/-- Number of nonzero binary digits, defined as the sum of base-two digits. -/
def binaryDigitWeight (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- The low part of x below the moving split at bit h. -/
def binaryLowPart (h x : ℕ) : ℤ :=
  (x % 2 ^ h : ℕ)

/-- The high quotient of x above the moving split at bit h. -/
def binaryHighPart (h x : ℕ) : ℤ :=
  (x / 2 ^ h : ℕ)

/-- Signed carry across the split: output high contribution minus input
high contribution. -/
def binaryCarry (k p h y y' : ℕ) : ℤ :=
  (2 : ℤ) ^ k * binaryHighPart h y' -
    (3 : ℤ) ^ p * binaryHighPart h y

/-- The sixteen binary positions immediately below split h are zero.
The meaningful window is used only with 16 ≤ h. -/
def binaryZeroWindow (h x : ℕ) : Prop :=
  x % 2 ^ h < 2 ^ (h - 16)

/-- A clean moving row: its upper limbs satisfy the homogeneous identity.
The natural exponent is legitimate under h ≤ k + h'. -/
def binaryCleanRow (k p h h' y y' : ℕ) : Prop :=
  (2 : ℤ) ^ (k + h' - h) * binaryHighPart h' y' =
    (3 : ℤ) ^ p * binaryHighPart h y

/-- A split with r+1 leading bits above the split. This is a
digit-length specification without logarithms or truncated exponents. -/
def binaryTopSplit (r h x : ℕ) : Prop :=
  2 ^ (h + r) ≤ x ∧ x < 2 ^ (h + r + 1)

/-- Zero-based scale r means an upper limb of r+1 binary digits. -/
def binaryCleanRunCap (r : ℕ) : ℕ := r / 11

/-- Effective clock at two consecutive moving splits. -/
def binaryMovingClock (a : Letter) (h h' : ℕ) : ℕ :=
  bitClock a + h' - h

/-- A finite strict path with t transitions and t+1 cuts. -/
def binaryStrictPath (t : ℕ) (x : ℕ → ℕ) (a : ℕ → Letter) : Prop :=
  ∀ i < t, Guard (a i) (x i) ∧ x (i + 1) = step (a i) (x i)

/-- Cleanliness of the row at index i, at one fixed moving scale. -/
def binaryCleanAt (x : ℕ → ℕ) (a : ℕ → Letter)
    (h : ℕ → ℕ) (i : ℕ) : Prop :=
  binaryCleanRow (bitClock (a i)) (ternaryClock (a i))
    (h i) (h (i + 1)) (x i) (x (i + 1))

/-- Accumulated effective binary clock along an interval of rows. -/
def binaryCleanIntervalClock (a : ℕ → Letter) (h : ℕ → ℕ)
    (s n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, binaryMovingClock (a (s + i))
    (h (s + i)) (h (s + i + 1))

/-- Accumulated ternary clock along the same interval. -/
def binaryCleanIntervalTernary (a : ℕ → Letter) (s n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ternaryClock (a (s + i))

/-- Natural indicator; the underlying propositions need not be decidable
by a supplied executable test. -/
def binaryIndicator (P : Prop) : ℕ := by
  classical
  exact if P then 1 else 0

/-- Number of dirty rows among the first t rows at a single scale. -/
def binaryDirtyCount (t : ℕ) (x : ℕ → ℕ) (a : ℕ → Letter)
    (h : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, binaryIndicator (¬ binaryCleanAt x a h i)

/-- The bit in position j, counting from the least significant bit. -/
def binaryDigitAt (x j : ℕ) : ℕ := x / 2 ^ j % 2

end StrictBoundedRuns

end



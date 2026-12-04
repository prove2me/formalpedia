-- Prove2me | Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding
-- name    : collatzStrictBoundedRunsEmbedding
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:16:29.331814+00:00
-- url     : https://prove2.me/theorems/47a4127b-a28a-5899-8e28-359cc225a016
-- title:
--   Rational erasure rows, finite cylinders and the ordinary Collatz coordinate
-- statement:
--   Extends the bundles `collatzStrictBoundedRuns` (letters $A,B$, guards, `step`, `bitClock` $=11,16$, `walk`, `Successful`), `collatzStrictBoundedRunsCycle` (`ternaryClock` $=7,10$) and `collatzStrictBoundedRunsOrbit` (`itineraryPrefix`), and through `collatzStrictBoundedRunsBinary` the earlier bundles. All names live in the namespace `StrictBoundedRuns`.
--
--   * Rational rows. `erasureShift` $=7/81$ and `erasureSlope a` $=3^{t_a}/2^{b_a}$ (a positive rational). `erasureOrbit e x0` is the rational orbit $x_{n+1}=\mathrm{slope}(e_n)\,(x_n+7/81)$; `erasurePrediction e E x0` follows the same letters but omits the translation $7/81$ at the marked rows $n\in E$; `erasureSuffix e i n` $=\prod_{j<n-i}\mathrm{slope}(e_{i+j})$.
--   * Cylinders. `finiteCylinderModulus w` $=10\cdot 2^{K(w)}$ with $K=$ `wordClock`; `itineraryCylinder e n` is the set of $x$ for which the first $n$ letters of $e$ form a successful word, and `itineraryCylinderModulus e n` the modulus of that cylinder.
--   * Ordinary Collatz map. `collatzT n` $=n/2$ for $n$ even and $(3n+1)/2$ for $n$ odd (shortcut map); `collatzL x` $=(108x+23)/5$ (the entrance coordinate, an exact division on native $x$). `collatzPacketA`, `collatzPacketB` are the parity words $[1,1,1,0,1,0,1,1,0,1,0]$ and $[1,1,1,0,1,0,1,1,0,1,0,1,1,0,1,0]$ (length $11$ and $16$) of the packets of $A$ and $B$; `collatzParityWord k y` lists the first $k$ parities of the orbit of $y$; `collatzTrace w y z` says that the parity word $w$ is read from $y$ and ends at $z$; `collatzPacketTime e n` $=K(e_0\dots e_{n-1})$, the ordinary time at the $n$-th strict cut.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_92.hex_38.Def_collatzStrictBoundedRunsBinary

noncomputable section

namespace StrictBoundedRuns

open scoped BigOperators

/-- The common translation in the rational strict rows. -/
def erasureShift : ℚ := 7 / 81

/-- The positive rational multiplier of a literal strict letter. -/
def erasureSlope (a : Letter) : ℚ :=
  (3 : ℚ) ^ ternaryClock a / (2 : ℚ) ^ bitClock a

/-- A word of length n is represented by the first n values of e.
Values of e at indices at least n do not enter any of the formulas. -/
def erasureOrbit (e : ℕ → Letter) (x0 : ℚ) : ℕ → ℚ
  | 0 => x0
  | n + 1 => erasureSlope (e n) * (erasureOrbit e x0 n + erasureShift)

/-- The erased prediction follows the same letters, omitting just the
affine translation at marked rows. In particular the letter is not
recomputed from the possibly altered state. -/
def erasurePrediction (e : ℕ → Letter) (E : Finset ℕ) (x0 : ℚ) : ℕ → ℚ
  | 0 => x0
  | n + 1 =>
      erasureSlope (e n) *
        (erasurePrediction e E x0 n + if n ∈ E then 0 else erasureShift)

/-- Product of the multipliers at rows i, i+1, ..., n-1.
The product is one for i=n. -/
def erasureSuffix (e : ℕ → Letter) (i n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range (n - i), erasureSlope (e (i + j))

/-- The modulus of a finite native strict cylinder, including the
    native-section factor 10. -/
def finiteCylinderModulus (w : List Letter) : ℕ :=
  10 * 2 ^ wordClock w

/-- The cylinder of the first n letters, using the existing
    itineraryPrefix definition. -/
def itineraryCylinder (e : ℕ → Letter) (n : ℕ) : Set ℕ :=
  {x | Successful (itineraryPrefix e n) x}

def itineraryCylinderModulus (e : ℕ → Letter) (n : ℕ) : ℕ :=
  finiteCylinderModulus (itineraryPrefix e n)

/-- The ordinary shortcut Collatz map, with one factor of two removed
    in the odd branch. -/
def collatzT (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The strict entrance coordinate. Division by five is exact on the
    native section. -/
def collatzL (x : ℕ) : ℕ :=
  (108 * x + 23) / 5

/-- Chronological parity words: 1 denotes the odd shortcut branch. -/
def collatzPacketA : List ℕ :=
  [1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0]

def collatzPacketB : List ℕ :=
  [1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0]

/-- The first k observed parities, including the parity of the starting
    state and excluding the parity of the final state. -/
def collatzParityWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, y => y % 2 :: collatzParityWord k (collatzT y)

/-- A trace proves both the parity word and the endpoint, recursively
    using the genuine shortcut map rather than a formal affine map. -/
def collatzTrace : List ℕ → ℕ → ℕ → Prop
  | [], y, z => y = z
  | b :: w, y, z => y % 2 = b ∧ collatzTrace w (collatzT y) z

/-- Ordinary time at the nth strict cut. -/
def collatzPacketTime (e : ℕ → Letter) (n : ℕ) : ℕ :=
  wordClock (itineraryPrefix e n)

end StrictBoundedRuns

end



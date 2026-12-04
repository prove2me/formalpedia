-- Prove2me | Definitions.hex_c6.hex_5e.Def_collatzStrictBoundedRunsFactors
-- name    : collatzStrictBoundedRunsFactors
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T14:56:53.664478+00:00
-- url     : https://prove2.me/theorems/c65ee6a4-b3ed-5f67-aec0-144b4dd2b542
-- title:
--   Orbit factors, packet parity words, stammering denominators and mechanical words
-- statement:
--   Extends `collatzStrictBoundedRunsEmbedding` and, through it, the earlier bundles (letters $A,B$, guards, `step`, `walk`, `Successful`, `wordClock` $K$, `wordTernary` $P$, `wordNumerator` $N$, `itineraryPrefix`, `itineraryState`, `collatzPacketA/B`, `logTwo`). Names live in `StrictBoundedRuns` and, for mechanical words, in `StrictBoundedRuns.Christoffel`.
--
--   * Factors of an infinite word $e$. `itinerarySegment e m n` is the length-$n$ factor $e_m\dots e_{m+n-1}$; `orbitFactorWordsOfLength l` lists all words of length $l$; `orbitFactors e l` is the finite set of length-$l$ factors occurring in $e$ and `orbitFactorComplexity e l` $=p_e(l)$ its cardinality. `orbitFactorsUpTo e N l` collects the factors starting before $N$, `orbitLowFactorCuts e x N l` the cuts $i<N$ whose state is below $10\cdot 2^{11l}$, and `orbitFactorOffset x` $=\lceil \log_2(x+2)/\log_2(2187/2048)\rceil$.
--   * Packet parity words. `collatzPacketWord a` is the parity word of the packet of $a$ and `collatzPackets w` their concatenation along $w$; `collatzTraceMul`, `collatzTraceAdd` are the affine coefficients of a shortcut parity word.
--   * Stammering. `stammeringDenominator V` $=2^{K(V)}-3^{P(V)}\in\mathbb Z$ and `stammeringGcd V` $=\gcd(2^{K(V)}-3^{P(V)},\,N(V))$.
--   * Mechanical words (`StrictBoundedRuns.Christoffel`). `floorA u v i` $=\lfloor iu/(u+v)\rfloor$, `mechanicalLetter u v i` is $A$ when $\lfloor (i+1)u/(u+v)\rfloor-\lfloor iu/(u+v)\rfloor=1$ and $B$ otherwise, and `mechanicalWord u v` is the word of the first $u+v$ letters (the lower Christoffel word of slope $u/(u+v)$); `floorNumerator`, `cycleDenominator` $=2^{K}-3^{P}$ and `letterSegment` are auxiliary.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR13.lean, sha256 b4bdb7f25ab03fcb29f84a27650254ef03dd0a77548aee8e5eaf1b75ceb7ab97. Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

noncomputable section

namespace StrictBoundedRuns

open scoped BigOperators

def itinerarySegment (e : ℕ → Letter) (m n : ℕ) : List Letter :=
  itineraryPrefix (fun i => e (m + i)) n

/-- The distinct length-l factors at starts 0 through N-1.
The factors may continue beyond cut N, as the itinerary is infinite. -/
def orbitFactorsUpTo (e : ℕ → Letter) (N l : ℕ) :
    Finset (List Letter) :=
  (Finset.range N).image (fun i => itinerarySegment e i l)

/-- The starts in the first N cuts strictly below the common
length-l cylinder threshold. -/
def orbitLowFactorCuts (e : ℕ → Letter) (x N l : ℕ) : Finset ℕ :=
  (Finset.range N).filter
    (fun i => itineraryState e x i < 10 * 2 ^ (11 * l))

/-- A finite universe of all words of the prescribed length, without
introducing any new global Fintype instance for Letter. -/
def orbitFactorWordsOfLength : ℕ → Finset (List Letter)
  | 0 => {[]}
  | l + 1 =>
      (orbitFactorWordsOfLength l).image (List.cons Letter.A) ∪
        (orbitFactorWordsOfLength l).image (List.cons Letter.B)

/-- All factors of length l in the one-sided infinite word, at
arbitrary natural starting indices. This is not the language of all
successful words from varying starting states. -/
noncomputable def orbitFactors (e : ℕ → Letter) (l : ℕ) :
    Finset (List Letter) := by
  classical
  exact (orbitFactorWordsOfLength l).filter
    (fun w => ∃ i : ℕ, itinerarySegment e i l = w)

/-- The global factor complexity p_e(l), as a finite cardinality. -/
noncomputable def orbitFactorComplexity (e : ℕ → Letter) (l : ℕ) : ℕ :=
  (orbitFactors e l).card

/-- An explicit additive constant depending only on the initial
native integer, not on the word, length, or number of observed cuts. -/
noncomputable def orbitFactorOffset (x : ℕ) : ℕ :=
  Nat.ceil (logTwo ((x : ℝ) + 2) / logTwo ((2187 : ℝ) / 2048))

/-- The affine coefficients of a chronological shortcut parity word. -/
def collatzTraceMul : List ℕ → ℕ
  | [] => 1
  | b :: w => (if b = 0 then 1 else 3) * collatzTraceMul w

def collatzTraceAdd : List ℕ → ℕ
  | [] => 0
  | b :: w =>
      (if b = 0 then 0 else 1) * collatzTraceMul w +
        2 * collatzTraceAdd w

def collatzPacketWord : Letter → List ℕ
  | .A => collatzPacketA
  | .B => collatzPacketB

def collatzPackets : List Letter → List ℕ
  | [] => []
  | a :: w => collatzPacketWord a ++ collatzPackets w

def stammeringDenominator (V : List Letter) : ℤ :=
  (2 : ℤ) ^ wordClock V - (3 : ℤ) ^ wordTernary V

def stammeringGcd (V : List Letter) : ℕ :=
  Int.gcd (stammeringDenominator V) (wordNumerator V : ℤ)

end StrictBoundedRuns

namespace StrictBoundedRuns.Christoffel

/-- A-prefix floor at cut i, with slope u / (u+v). -/
def floorA (u v i : ℕ) : ℕ := i * u / (u + v)

def floorDelta (u v i : ℕ) : ℕ :=
  floorA u v (i + 1) - floorA u v i

def mechanicalLetter (u v i : ℕ) : Letter :=
  if floorDelta u v i = 1 then Letter.A else Letter.B

/-- Chronological list of the first i floor increments. -/
def mechanicalPrefix (u v : ℕ) : ℕ → List Letter
  | 0 => []
  | i + 1 => mechanicalPrefix u v i ++ [mechanicalLetter u v i]

def mechanicalWord (u v : ℕ) : List Letter :=
  mechanicalPrefix u v (u + v)

/-- Exact floor-driven numerator recurrence; independent of wordNumerator. -/
def floorNumerator (u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
      3 ^ ternaryClock (mechanicalLetter u v i) * floorNumerator u v i +
        2 ^ (11 * floorA u v i + 16 * (i - floorA u v i)) *
          offset (mechanicalLetter u v i)

/-- The natural denominator is used only in the contracting direction. -/
def cycleDenominator (w : List Letter) : ℕ :=
  2 ^ wordClock w - 3 ^ wordTernary w

/-- A finite chronological segment of a letter sequence. -/
def letterSegment (f : ℕ → Letter) (a : ℕ) : ℕ → List Letter
  | 0 => []
  | l + 1 => letterSegment f a l ++ [f (a + l)]

end StrictBoundedRuns.Christoffel

end



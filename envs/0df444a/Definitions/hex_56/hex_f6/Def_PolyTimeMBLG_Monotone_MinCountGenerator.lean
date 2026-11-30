-- Prove2me | Definitions.hex_56.hex_f6.Def_PolyTimeMBLG_Monotone_MinCountGenerator
-- name    : PolyTimeMBLG_Monotone_MinCountGenerator
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:31:11.994547+00:00
-- url     : https://prove2.me/theorems/56f6d96e-015d-528c-88a9-f80dc935185d
-- title:
--   Minimal-count maximal-unmarked-word generator (proof of Theorem 11)
-- statement:
--   The polynomial-time generator of Theorem 11, written on raw data: words are lists of bits, and the history is the word length $n$ together with the list $x^1,\dots,x^i$ of printed (marked) words.
--
--   For a set $S$ of marked words, an **upper cover** of a word $x$ is a word obtained by switching one $0$-bit of $x$ to $1$, and a **lower cover** is obtained by switching one $1$-bit to $0$.
--
--   1. **Safe candidates** are the unmarked upper covers of marked words. Any such word $y$ lies above a marked word, so $f(y)=1$ for every monotone $f$ consistent with the stream.
--   2. If there is no safe candidate, the marked set is closed upwards (a *crucial moment*). The **maximal candidates** are the unmarked words all of whose upper covers are marked; they are found among the all-ones word $1^n$ and the lower covers of marked words.
--   3. At a crucial moment the generator outputs, among the maximal candidates, the first one that occurs least often in the list `hist` of outputs given at earlier crucial moments; otherwise it outputs the first safe candidate.
--   4. The list `hist` is computed by replaying the stream: for $k=0,1,\dots,i-1$, the moment $k$ (marked words $x^1,\dots,x^k$) is tested for being crucial, and if so its output is appended.
--
--   The generator `gen` returns, on a history of length-$n$ words, the first $n$ bits of this output (padded with $0$ if needed; the output always has length $n$ on valid histories).
--
--   This is the strategy in the proof of Theorem 11: maintain the set $M$ of maximal non-marked words and, at crucial moments, output an element of $M$ that has been output the minimum number of times.
--
--   **Formalization Note** All operations are list operations (`take`, `drop`, `filter`, `map`, `find?`, `count`, `foldl` over `List.range`) so that the running time can be certified in a list-based polynomial-time calculus.
-- source:
--   Jimenez, Kozachinskiy, Opazo, Polynomial-Time Mistake-Bounded Language Generation, STOC 2027 submission #402, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/402.pdf, Section 5, proof of Theorem 11, pp. 7-8

import Mathlib
import Definitions.hex_3d.hex_87.Def_PolyTimeMBLG_Monotone_Generation

namespace PolyTimeMBLG.Monotone.Alg

/-- The word `x` with its `j`-th bit replaced by `b`. -/
def setBit (x : List Bool) (j : ℕ) (b : Bool) : List Bool :=
  x.take j ++ b :: x.drop (j + 1)

/-- Upper covers of `x`: the words obtained by switching one `0`-bit of `x` to `1`. -/
def ups (x : List Bool) : List (List Bool) :=
  ((List.range x.length).filter (fun j => !(x.getD j false))).map (fun j => setBit x j true)

/-- Lower covers of `x`: the words obtained by switching one `1`-bit of `x` to `0`. -/
def downs (x : List Bool) : List (List Bool) :=
  ((List.range x.length).filter (fun j => x.getD j false)).map (fun j => setBit x j false)

/-- Safe candidates: unmarked upper covers of marked words. -/
def safeCands (S : List (List Bool)) : List (List Bool) :=
  (S.flatMap ups).filter (fun y => !decide (y ∈ S))

/-- Candidates for maximal unmarked words: the all-ones word and the lower covers of marked
words that are unmarked and whose upper covers are all marked. -/
def maxCands (n : ℕ) (S : List (List Bool)) : List (List Bool) :=
  (List.replicate n true :: S.flatMap downs).filter
    (fun y => !decide (y ∈ S) && (ups y).all (fun z => decide (z ∈ S)))

/-- The first candidate whose number of occurrences in `hist` is minimal (or `dflt`). -/
def pickMin (hist : List (List Bool)) (dflt : List Bool) (cands : List (List Bool)) :
    List Bool :=
  (cands.find? (fun y => cands.all (fun z => decide (hist.count y ≤ hist.count z)))).getD dflt

/-- The output on marked words `S` with crucial-output history `hist`: a safe candidate if there
is one, otherwise a maximal unmarked word that was output least often at crucial moments. -/
def chooseOut (n : ℕ) (S hist : List (List Bool)) : List Bool :=
  if (safeCands S).isEmpty then pickMin hist (List.replicate n true) (maxCands n S)
  else (safeCands S).headD []

/-- One step of the history fold: at index `i` (marked words `xs.take i`), record the output
if the moment is crucial (no safe candidate). -/
def histStep (p : ℕ × List (List Bool)) (hist : List (List Bool)) (i : ℕ) :
    List (List Bool) :=
  if (safeCands (p.2.take i)).isEmpty then
    hist ++ [pickMin hist (List.replicate p.1 true) (maxCands p.1 (p.2.take i))]
  else hist

/-- The crucial outputs at the moments `0, 1, …, k - 1`, in order. -/
def histOf (n : ℕ) (xs : List (List Bool)) (k : ℕ) : List (List Bool) :=
  (List.range k).foldl (histStep (n, xs)) []

/-- The generator on raw data: length `n` and printed words `xs`. -/
def core (n : ℕ) (xs : List (List Bool)) : List Bool :=
  chooseOut n xs (histOf n xs xs.length)

/-- The generator of Theorem 11 (minimal-count maximal unmarked word at crucial moments). -/
def gen : Generator := fun h i => (core h.1 (h.2.1.map List.ofFn)).getD i.val false

end PolyTimeMBLG.Monotone.Alg



-- Prove2me | Definitions.hex_f3.hex_86.Def_RabinDifficulty_Computes
-- name    : RabinDifficulty_Computes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:50.486281+00:00
-- url     : https://prove2.me/theorems/f386a9ae-ac9f-53d1-b069-30f70539bd16
-- title:
--   Computing a function by a Post system, computable functions, recursive sets and decidable systems (Definition 2)
-- statement:
--   **Definition 2.** Let $L$ be a Post system and $\omega$ a word on its alphabet. The pair $(L,\omega)$ **computes** $f$ if for all integers $n,m$: $\vdash_L\omega\bar n=\bar m\iff f(n)=m$. A function is **computable (recursive)** iff some system computes it. A set $S$ of integers is **recursive** (its decision problem is solvable) iff its characteristic function, $1$ on $S$ and $0$ off $S$, is computable (Introduction, pp. 3-4). A Post system is **decidable** iff the set of (Gödel numbers of) its theorems is recursive, for a fixed Gödel numbering of all words on its alphabet assuming all integers as values (§4, pp. 16-17).
--
--   **Formalization Note** `Computes L ω f` includes that $\omega$ is on the alphabet of $L$. `PostComputable f` is the report's notion, not Mathlib's `Computable`. `charFn S = S.indicator 1`. The Gödel numbering is the bijective base-$a$ numbering `wordOfNat` of the words on the alphabet of $L$ without repetitions ($a\ge2$ symbols): $0\mapsto$ the empty word, $k+1\mapsto A[k \bmod a]$ followed by the word numbered $\lfloor k/a\rfloor$. `L.IsDecidable` is `RecursiveSet {k | L.Provable (L.wordNumbering k)}`.
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Definition 2, p. 7 (PDF 10); Introduction pp. 3-4 (PDF 6-7); §4 pp. 16-17 (PDF 19-20)

import Mathlib
import Definitions.hex_da.hex_9e.Def_RabinDifficulty_PostSystem

/-!
# Computing a function by a Post system; recursive sets; decidable systems (Definition 2)

Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Definition 2, p. 7 (PDF 10):

"Let L be a Post system and ω a word on the alphabet of L. The pair (L,ω) is said to compute the
function f if for all integers n,m  ⊢_L ω n̄ = m̄ ⟷ f(n) = m. We shall usually drop the reference
to ω and simply say that L computes f. A function f is computable (recursive) if and only if
there exists a system L computing it."

Introduction, pp. 3-4 (PDF 6-7): "By the decision problem of a set S of integers we mean the
problem of deciding for each integer i whether i ∈ S. … The decision problem of S is called
solvable if S is recursive." A set is recursive when its characteristic function (1 on `S`,
0 off `S`) is computable.

Section 4, pp. 16-17 (PDF 19-20) speaks of decidable and undecidable Post systems without a
definition; its proof uses "a fixed Gödel numbering of all words on the alphabet of L assuming
all integers as values". Reading: `L` is decidable when the set of numbers of its theorems is
recursive, for the bijective base-`a` numbering `wordOfNat` of the words on the alphabet of `L`
(`a` = number of distinct symbols, `a ≥ 2`): `0 ↦` the empty word,
`k + 1 ↦ A[k mod a] :: wordOfNat (k / a)` with `A` the alphabet without repetitions. It is a
bijection from `ℕ` onto the words on the alphabet.

"Computable" and "recursive" for functions `ℕ → ℕ` and sets of integers are the report's own
notion (`PostComputable`, `RecursiveSet`), not Mathlib's `Computable`.
-/

namespace RabinDifficulty

open PostSystem

/-- Definition 2: the pair `(L, ω)` computes `f`: `ω` is a word on the alphabet of `L` and for
all `n k`, `⊢_L ω n̄ = k̄ ⟷ f(n) = k`. -/
def Computes (L : PostSystem) (ω : Word) (f : ℕ → ℕ) : Prop :=
  L.OnAlphabet ω ∧ ∀ n k : ℕ, L.Provable (formula ω n k) ↔ f n = k

/-- Definition 2: `f` is computable (recursive): some pair `(L, ω)` computes it. -/
def PostComputable (f : ℕ → ℕ) : Prop := ∃ (L : PostSystem) (ω : Word), Computes L ω f

/-- The characteristic function of a set of integers: `1` on `S`, `0` off `S`. -/
noncomputable def charFn (S : Set ℕ) : ℕ → ℕ := S.indicator 1

/-- `S` is recursive (its decision problem is solvable): its characteristic function is
computable. -/
def RecursiveSet (S : Set ℕ) : Prop := PostComputable (charFn S)

/-- The bijective base-`a` numbering of the words on the list of symbols `A` (`a = A.length`):
`0` is the empty word and `k + 1` is `A[k mod a]` followed by the word numbered `k / a`. -/
def wordOfNat (A : List ℕ) : ℕ → Word
  | 0 => []
  | k + 1 => A.getD (k % A.length) 0 :: wordOfNat A (k / A.length)
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

/-- The fixed Gödel numbering of the words on the alphabet of `L`. -/
def PostSystem.wordNumbering (L : PostSystem) : ℕ → Word := wordOfNat L.alphabet.dedup

/-- `L` is decidable: the set of numbers of its theorems is recursive. -/
def PostSystem.IsDecidable (L : PostSystem) : Prop :=
  RecursiveSet {k | L.Provable (L.wordNumbering k)}

end RabinDifficulty



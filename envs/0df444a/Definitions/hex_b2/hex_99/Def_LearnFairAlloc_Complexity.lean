-- Prove2me | Definitions.hex_b2.hex_99.Def_LearnFairAlloc_Complexity
-- name    : LearnFairAlloc_Complexity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:24.425536+00:00
-- url     : https://prove2.me/theorems/b2998ead-b633-52ab-b6b3-6f08d859fae6
-- title:
--   Forbidden-Tuple Elimination and its interval/contiguous variant as languages
-- statement:
--   An input of Forbidden-Tuple Elimination consists of $n$, $m$ and a list of tuples $(i,B,B')$ with $i\in\{0,\dots,n-1\}$, $B,B'\subseteq\{0,\dots,m-1\}$ and $B\cap B'=\emptyset$. The answer is yes iff some almost-contiguous allocation of the $m$ items to the $n$ agents is consistent with every tuple. Inputs are written over a three-letter alphabet. The string gives $n$ and $m$ in unary, each followed by a separator. Each tuple follows as $i$ in unary, a separator, and the characteristic strings of $B$ and $B'$, each of length $m$. The language contains the codes of the yes-inputs, and strings that are not codes of valid inputs are outside it. The restricted language contains the codes of inputs whose tuple bundles are all intervals and for which some *contiguous* allocation is consistent with every tuple. NP-completeness is the published `CookPvsNP.NPComplete`: the language is in NP, and every NP language over a finite nonempty alphabet reduces to it by a polynomial-time many-one reduction. Both are defined for one-tape Turing machines.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Theorem 10 and its proof, p. 39 (PDF 40)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_67.hex_53.Def_LearnFairAlloc_Model
import Definitions.hex_13.hex_b4.Def_LearnFairAlloc_Feedback

/-!
# Forbidden-Tuple Elimination as a language

Liu, Kempe and Micha, arXiv:2606.31457v3, Theorem 10 and its proof, p. 39 (PDF 40).

Forbidden-Tuple Elimination: given `n`, `m` and a blacklist of tuples `(i, B, B′)` with
`i ∈ [n]`, `B, B′ ⊆ [m]` and `B ∩ B′ = ∅`, is there an almost-contiguous allocation `A` of the
`m` items to the `n` agents such that for all `(i, B, B′)` in the blacklist, `A_i ≠ B` or
`A_j ≠ B′` for all `j ≠ i`? The restricted variant takes only blacklists whose bundles are all
intervals and asks for a contiguous allocation.

Encoding (a reading; the paper fixes none). Strings over the three-letter alphabet `FTSym`:
`n` and `m` in unary, each separated by `sep`; then the tuples one after another, a tuple
`(i, B, B′)` written as `i` in unary (agents `0, …, n − 1`), `sep`, and the characteristic
strings of `B` and `B′` (length `m` each, `one`/`zero`). The parse is unique. A string is in a
language iff it is the code of an input satisfying the input conditions whose answer is yes;
strings that are not codes of valid inputs are outside it. NP-completeness refers to the
published `CookPvsNP` classes (one-tape Turing machines, polynomial-time many-one reductions).
-/

namespace LearnFairAlloc

/-- The input alphabet of Forbidden-Tuple Elimination. -/
inductive FTSym where
  | one
  | zero
  | sep
  deriving DecidableEq

instance : Fintype FTSym where
  elems := {FTSym.one, FTSym.zero, FTSym.sep}
  complete := by intro x; cases x <;> simp

/-- Unary code of a natural number. -/
def unaryCode (k : ℕ) : List FTSym := List.replicate k FTSym.one

/-- Characteristic string of a bundle `B ⊆ Fin m`, in the order of the items. -/
def charCode (m : ℕ) (B : Finset (Fin m)) : List FTSym :=
  List.ofFn fun x : Fin m => if x ∈ B then FTSym.one else FTSym.zero

/-- Code of a blacklist tuple `(i, B, B′)`. -/
def tupleCode {n m : ℕ} (τ : BlTuple n m) : List FTSym :=
  unaryCode τ.1.val ++ [FTSym.sep] ++ charCode m τ.2.1 ++ charCode m τ.2.2

/-- Code of an input `(n, m, blacklist)`. -/
def fteCode (n m : ℕ) (bl : List (BlTuple n m)) : List FTSym :=
  unaryCode n ++ [FTSym.sep] ++ unaryCode m ++ [FTSym.sep] ++ bl.flatMap tupleCode

/-- The language Forbidden-Tuple Elimination (proof of Theorem 10, p. 39, PDF 40). -/
def FTELang : CookPvsNP.Lang FTSym :=
  { s | ∃ (n m : ℕ) (bl : List (BlTuple n m)),
      s = fteCode n m bl ∧ (∀ τ ∈ bl, Disjoint τ.2.1 τ.2.2) ∧
      ∃ A : Fin n → Finset (Fin m),
        IsAllocation A ∧ IsAlmostContiguous A ∧ ConsistentWith A {τ | τ ∈ bl} }

/-- The restricted variant (Theorem 10, second sentence): every bundle in a blacklist tuple is an
interval, and the sought allocation is contiguous. -/
def FTEIntervalLang : CookPvsNP.Lang FTSym :=
  { s | ∃ (n m : ℕ) (bl : List (BlTuple n m)),
      s = fteCode n m bl ∧ (∀ τ ∈ bl, Disjoint τ.2.1 τ.2.2) ∧
      (∀ τ ∈ bl, IsIntervalBundle τ.2.1 ∧ IsIntervalBundle τ.2.2) ∧
      ∃ A : Fin n → Finset (Fin m),
        IsAllocation A ∧ IsContiguous A ∧ ConsistentWith A {τ | τ ∈ bl} }

end LearnFairAlloc



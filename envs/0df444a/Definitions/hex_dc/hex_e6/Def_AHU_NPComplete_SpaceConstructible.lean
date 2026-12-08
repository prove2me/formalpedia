-- Prove2me | Definitions.hex_dc.hex_e6.Def_AHU_NPComplete_SpaceConstructible
-- name    : AHU_NPComplete_SpaceConstructible
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:56:24.447062+00:00
-- url     : https://prove2.me/theorems/dce63153-81a9-56eb-8ae9-84198c0ca9e3
-- title:
--   NDTM and DTM space complexity; space-constructible functions (§10.1, §1.6)
-- statement:
--   An NDTM $M$ is **of space complexity $S(n)$** if for every accepted input of length $n$ there is some sequence of moves leading to acceptance in which at most $S(n)$ different cells are scanned on any one tape (p. 367). The space complexity of a DTM is the maximum distance from the left end of a tape which a tape head scans, over all inputs of length $n$ (pp. 30–31); `DTMSpaceBound M S'` says that on every input $w$ every head stays within the first $S'(|w|)$ cells in every reachable ID. A function $S(n)$ is **space-constructible** if there is a DTM which, given an input of length $n$, places a special marker symbol on the $S(n)$th tape square of one of its tapes without using more than $S(n)$ cells on any tape (pp. 368–369).
--
--   **Formalization Note** The scanned cells of a tape along a sequence of moves are the head positions on that tape. The $S(n)$th square is cell $S(n)-1$; the marker is neither the blank nor an input symbol; the constructing DTM reads unary inputs (the condition depends only on the length $n$). A constructible $S$ has $S(n)\ge1$, since the head scans cell $0$ initially. The book's examples of constructible functions on p. 369 (polynomials, $\lceil n\log(n+1)\rceil$) have $S(0)=0$; like the book's own definition, which counts the cell scanned initially, this definition admits them only after replacing $S(0)$ by a positive value.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Section 10.1, pp. 367–369 (DTM space: Section 1.6, pp. 30–31)

import Mathlib
import Definitions.hex_15.hex_2b.Def_AHU_NPComplete_NDTM

/-!
Space complexity of NDTMs and DTMs, and space-constructible functions — Aho, Hopcroft & Ullman,
*The Design and Analysis of Computer Algorithms* (1974), §10.1, pp. 367–369, and §1.6, pp. 30–31.

* NDTM space complexity (p. 367): "`M` is of space complexity `S(n)` if for every accepted input
  of length `n` there is some sequence of moves leading to acceptance in which at most `S(n)`
  different cells are scanned on any one tape."
* DTM space complexity (pp. 30–31): "the maximum distance from the left end of a tape which a tape
  head scans", over all inputs of length `n`.  `DTMSpaceBound M S'` says that on every input `w`
  every head stays within the first `S'(|w|)` cells in every reachable ID, i.e. the space
  complexity of `M` is defined and at most `S'`.
* Space-constructible (pp. 368–369): "a function `S(n)` is space-constructible if there is a DTM
  `M` which when given an input of length `n` will place a special marker symbol on the `S(n)`th
  tape square of one of its tapes without using more than `S(n)` cells on any tape."  The `S(n)`th
  square is cell `S(n) - 1` (cells numbered from `0`); the inputs are unary strings of length `n`
  (the book's condition depends only on the length).
-/

namespace AHU.NPComplete

variable {I : Type}

/-- The cells of tape `i` scanned during the sequence of moves `C 0 ⊢ C 1 ⊢ ⋯ ⊢ C q`: the head
positions on tape `i` in `C 0, …, C q`. -/
def NDTM.scannedCells (M : NDTM I) (C : ℕ → M.ID) (q : ℕ) (i : Fin M.k) : Finset ℕ :=
  (Finset.range (q + 1)).image (fun t => (C t).head i)

/-- p. 367: the NDTM `M` is of space complexity `S(n)`: every accepted input `w` has a sequence of
moves `C 0 ⊢ ⋯ ⊢ C q` from the initial ID to an ID with state `q_f` in which at most `S(|w|)`
different cells are scanned on any one tape. -/
def NDTM.HasSpaceComplexity (M : NDTM I) (S : ℕ → ℕ) : Prop :=
  ∀ w ∈ M.language, ∃ (q : ℕ) (C : ℕ → M.ID),
    C 0 = M.initID w ∧ (∀ t < q, M.Step (C t) (C (t + 1))) ∧ (C q).state = M.qf ∧
    ∀ i, (M.scannedCells C q i).card ≤ S w.length

/-- pp. 30–31: on every input `w`, in every ID reachable from the initial one, every head of `M` is
on one of the first `S'(|w|)` cells of its tape.  For a DTM this says that its space complexity
is defined and at most `S'`. -/
def NDTM.DTMSpaceBound (M : NDTM I) (S' : ℕ → ℕ) : Prop :=
  ∀ w D, M.Reaches (M.initID w) D → ∀ i, D.head i < S' w.length

/-- pp. 368–369: `S` is space-constructible: some DTM `M` (with unary input), given an input of
length `n`, places a special marker symbol `mk` (neither blank nor an input symbol) on the `S(n)`th
square (cell `S(n) - 1`) of one of its tapes, and never scans more than `S(n)` cells on any tape. -/
def SpaceConstructible (S : ℕ → ℕ) : Prop :=
  ∃ (M : NDTM Unit) (mk : M.T), M.IsDeterministic ∧ mk ≠ M.blank ∧ (∀ a, M.inp a ≠ mk) ∧
    ∀ w : List Unit,
      (∃ D, M.Reaches (M.initID w) D ∧ ∃ i, D.tape i (S w.length - 1) = mk) ∧
      (∀ D, M.Reaches (M.initID w) D → ∀ i, D.head i < S w.length)

end AHU.NPComplete



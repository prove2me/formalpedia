-- Prove2me | Definitions.hex_e1.hex_71.Def_AHU_Sorting_Rp
-- name    : AHU_Sorting_Rp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:56:38.025415+00:00
-- url     : https://prove2.me/theorems/e171ebcd-3cba-55e1-93c5-ef99f2cd1f0b
-- title:
--   The relation R_p of a path, its transitive closure R_p⁺, and "path p determines that a_m is the k-th smallest" (§3.7)
-- statement:
--   Let $p$ be a path of a decision tree on $a_1,\dots,a_n$ starting at the root. The relation $R_p$ is defined by $a_i\,R_p\,a_j$ if the two distinct elements $a_i$ and $a_j$ are compared at some vertex on $p$ and the outcome of that comparison is either $a_i<a_j$ or $a_i\le a_j$ (a comparison of $a$ with $b$ has outcome $a<b$ or $b\le a$). $R_p^+$ is the transitive closure of $R_p$.
--
--   An input **follows** $p$ if every comparison on $p$ has, on that input, the outcome recorded on $p$. **Path $p$ determines that $a_m$ is the $k$th smallest** if some input of $n$ distinct elements follows $p$ and, on every input of $n$ distinct elements of any linearly ordered set that follows $p$, $a_m$ is the $k$th smallest element.
--
--   **Formalization Note.** The elements are distinct, so "distinct elements" is "distinct indices". The book does not define "determines"; the reading above (which requires $p$ to be followed by some input) is the one its proof of Lemma 3.3 uses, since that proof builds linear orders consistent with $R_p^+$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §3.7, definition of R_p and R_p⁺, p. 100 (with its footnotes)

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_1f.hex_7a.Def_AHU_Sorting_Selects

/-!
# The relation `R_p` of a path and its transitive closure `R_p⁺` — AHU §3.7, p. 100

Aho, Hopcroft & Ullman (1974), §3.7 (p. 100): "Every path `p` in `T` defines a relation `R_p` on
`S` such that `a_i R_p a_j` if two distinct elements `a_i` and `a_j` are compared at some vertex on
`p` and the outcome of that comparison is either `a_i < a_j` or `a_i ≤ a_j`. Let `R_p⁺` be the
transitive closure of the relation `R_p`." Footnote: each comparison `a` vs `b` has outcome
`a < b` or `b ≤ a`.

A path `p` is the list of its comparisons with outcomes (`Comparison`). `⟨i, j, true⟩ ∈ p` is the
outcome `a_i < a_j`; `⟨j, i, false⟩ ∈ p` is the outcome `a_j ≥ a_i`, i.e. `a_i ≤ a_j`. The
elements are distinct, so "distinct elements" means distinct indices.

*Path `p` determines that `a_m` is the `k`th smallest* (Lemma 3.3, p. 100) is read as: some input
of distinct elements follows `p`, and on every input of distinct elements that follows `p`,
`a_m` is the `k`th smallest. An input *follows* `p` if every comparison on `p` has, on that input,
the outcome recorded on `p`.
-/

namespace AHU.Sorting

variable {n : ℕ}

/-- `R_p`: `Rp p i j` iff `i ≠ j` and `a_i`, `a_j` are compared on `p` with outcome `a_i < a_j`
(recorded `⟨i, j, true⟩`) or `a_i ≤ a_j` (recorded `⟨j, i, false⟩`, i.e. `a_j ≥ a_i`). -/
def Rp (p : List (Comparison n)) (i j : Fin n) : Prop :=
  i ≠ j ∧ ((⟨i, j, true⟩ : Comparison n) ∈ p ∨ (⟨j, i, false⟩ : Comparison n) ∈ p)

/-- `R_p⁺`, the transitive closure of `R_p`. -/
def RpPlus (p : List (Comparison n)) : Fin n → Fin n → Prop :=
  Relation.TransGen (Rp p)

/-- The input `a` follows the path `p`: every comparison `a_i` vs `a_j` on `p` has outcome
`a_i < a_j` on `a` exactly when `p` records `a_i < a_j`. -/
def Follows {α : Type} [LinearOrder α] (a : Fin n → α) (p : List (Comparison n)) : Prop :=
  ∀ c ∈ p, (a c.i < a c.j ↔ c.less = true)

/-- Path `p` determines that `a_m` is the `k`th smallest: some input of distinct elements follows
`p`, and on every input of distinct elements that follows `p`, `a_m` is the `k`th smallest. -/
def PathDetermines (p : List (Comparison n)) (m : Fin n) (k : ℕ) : Prop :=
  (∃ (α : Type) (_ : LinearOrder α) (a : Fin n → α), Function.Injective a ∧ Follows a p) ∧
    ∀ (α : Type) [LinearOrder α] (a : Fin n → α), Function.Injective a → Follows a p →
      IsKthSmallest a m k

end AHU.Sorting



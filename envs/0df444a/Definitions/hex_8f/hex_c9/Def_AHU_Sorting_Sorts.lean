-- Prove2me | Definitions.hex_8f.hex_c9.Def_AHU_Sorting_Sorts
-- name    : AHU_Sorting_Sorts
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:25.418782+00:00
-- url     : https://prove2.me/theorems/8fc9de73-ba34-5dda-a0db-0ed5aedddccd
-- title:
--   A decision tree that sorts n distinct elements (§3.3, Fig. 1.18)
-- statement:
--   A decision tree for sorting $n$ elements has leaves labelled by orders "$a_{\sigma(1)}<a_{\sigma(2)}<\dots<a_{\sigma(n)}$", i.e. by permutations $\sigma$ of $\{1,\dots,n\}$. The tree **sorts $n$ distinct elements** if for every input $a_1,\dots,a_n$ of distinct elements of any linearly ordered set, the leaf reached is labelled with the permutation $\sigma$ for which $a_{\sigma(1)}<a_{\sigma(2)}<\dots<a_{\sigma(n)}$.
--
--   **Formalization Note.** Leaf labels are permutations of `Fin n`; the condition is that $a\circ\sigma$ is strictly increasing. The quantification is over every linearly ordered type in `Type` and every injective input.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §3.3, p. 86, with Fig. 1.18, p. 25, and the proof of Theorem 3.4, p. 87

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree

/-!
# A decision tree that sorts `n` elements — AHU §1.5 (Fig. 1.18, p. 25) and §3.3 (p. 86)

Aho, Hopcroft & Ullman (1974), §3.3 (p. 86): "Assume that there are `n` distinct elements
`a_1, a_2, …, a_n` which are to be sorted. An algorithm that sorts by comparisons can be represented
by a decision tree"; Fig. 1.18 labels each leaf with an order ("Order is `a < c < b`"), and the
proof of Theorem 3.4 (p. 87) reads "the result of sorting `n` elements can be any one of the `n!`
permutations of the input".

A sorting tree has leaves labelled by permutations `σ` of `{0, …, n-1}`; the label `σ` states the
order `a_{σ 0} < a_{σ 1} < ⋯ < a_{σ (n-1)}`. The tree *sorts* if on every input of `n` distinct
elements of any linearly ordered set the leaf reached states the true order of the input.
-/

namespace AHU.Sorting

/-- `Sorts T`: on every input `a_0, …, a_{n-1}` of distinct elements of a linearly ordered set,
the leaf reached is labelled with the permutation `σ` listing the input in increasing order
(`a_{σ 0} < a_{σ 1} < ⋯`). -/
def Sorts {n : ℕ} (T : DecisionTree n (Equiv.Perm (Fin n))) : Prop :=
  ∀ (α : Type) [LinearOrder α] (a : Fin n → α), Function.Injective a →
    StrictMono (a ∘ ⇑(T.eval a))

end AHU.Sorting



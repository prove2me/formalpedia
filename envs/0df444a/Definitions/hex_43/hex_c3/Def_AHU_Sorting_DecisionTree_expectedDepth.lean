-- Prove2me | Definitions.hex_43.hex_c3.Def_AHU_Sorting_DecisionTree_expectedDepth
-- name    : AHU_Sorting_DecisionTree_expectedDepth
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:25.254272+00:00
-- url     : https://prove2.me/theorems/43c3de62-b4cd-58e0-a3b8-fb1ebb3a596f
-- title:
--   Expected depth Σ p_i d_i of a decision tree when all n! input permutations are equally likely (§3.5)
-- statement:
--   Let $T$ be a decision tree on $n$ inputs and let $b_1,\dots,b_n$ be a sequence of elements of a linearly ordered set. Assume all $n!$ permutations of the sequence are equally likely to appear as input. The probability $p_i$ of the $i$th leaf is the number of permutations $\pi$ for which the input $b_{\pi(1)},\dots,b_{\pi(n)}$ reaches that leaf, divided by $n!$; $d_i$ is its depth. The **expected depth** of $T$ is $\sum_i p_i d_i$.
--
--   **Formalization Note.** Leaves are identified with their root-to-leaf paths; the sum runs over the leaves reached by some permutation of $b$ (the other leaves have $p_i=0$ and contribute nothing). `leafProb` is $p_i$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §3.5, definition of expected depth, p. 92

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree

/-!
# Expected depth of a decision tree under equally likely input orders — AHU §3.5, p. 92

Aho, Hopcroft & Ullman (1974), §3.5 (p. 92): "the natural assumption … is that every permutation of
the sequence to be sorted is equally likely to appear as an input"; one associates with each leaf
`v` the probability that `v` is reached, and the *expected depth* of the decision tree is
`Σ_i p_i d_i`, where `p_i` is the probability of reaching the `i`th leaf and `d_i` is its depth.

Here the input sequence is `b : Fin n → α`; its `n!` permutations `b ∘ π` (`π` a permutation of
`Fin n`) are equally likely. A leaf is identified with its root-to-leaf path `p`; it is reached on
input `b ∘ π` iff `T.pathOn (b ∘ π) = p`, so `p_p = #{π | T.pathOn (b ∘ π) = p} / n!` and
`d_p = p.length`. The sum runs over the leaves reached with positive probability; the other leaves
have `p_i = 0` and contribute nothing.
-/

namespace AHU.Sorting

namespace DecisionTree

variable {n : ℕ} {β : Type}

/-- The probability that the leaf with root-to-leaf path `p` is reached when the input is a
uniformly random one of the `n!` permutations of the sequence `b`. -/
noncomputable def leafProb (T : DecisionTree n β) {α : Type} [LinearOrder α] (b : Fin n → α)
    (p : List (Comparison n)) : ℝ :=
  ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => T.pathOn (b ∘ ⇑π) = p)).card : ℝ) /
    (n.factorial : ℝ)

/-- The expected depth `Σ_i p_i d_i` of `T` when all `n!` permutations of the input sequence `b`
are equally likely (sum over the leaves reached by some permutation of `b`). -/
noncomputable def expectedDepth (T : DecisionTree n β) {α : Type} [LinearOrder α]
    (b : Fin n → α) : ℝ :=
  ∑ p ∈ Finset.univ.image (fun π : Equiv.Perm (Fin n) => T.pathOn (b ∘ ⇑π)),
    T.leafProb b p * (p.length : ℝ)

end DecisionTree

end AHU.Sorting



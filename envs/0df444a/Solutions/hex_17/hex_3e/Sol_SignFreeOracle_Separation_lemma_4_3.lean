-- Prove2me | solution 1 for SignFreeOracle.Separation.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:19:19.684738+00:00
-- url     : https://prove2.me/submissions/62e17a87-d276-442e-92c1-1c62b2f1a0af

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family
import Definitions.hex_ff.hex_5c.Def_SignFreeOracle_Separation_Experiments
import Theorems.hex_93.hex_0b.Thm_SignFreeOracle_Separation_Tree_hitting_general

set_option autoImplicit false

open SignFreeOracle.Separation QAlgorithms.Complexity

theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    let T := selfSimilar n (Nat.sqrt n)
    ∀ (root : Fin T.size), root.val = 0 →
    ∀ (q : ℕ) (A : RandomQuery (Fin T.size × ℕ) (Fin T.size) (Fin T.size)),
      q < 2 ^ Nat.sqrt n → A.budget q → RootLocal (treeGraph T) A root →
      permMean (fun π => traceProbability A (anyGraphQuery (treeGraph T) π) (π root)
        (fun history => (π.symm (π root)).val ∈ T.marked ∨
          ∃ e ∈ history, (π.symm e.1.1).val ∈ T.marked ∨ (π.symm e.2).val ∈ T.marked)) ≤
        (2 : ℝ) ^ (-2 * (n : ℝ) * logN n) := by
  obtain ⟨n₀, h⟩ := SignFreeOracle.Separation.Tree.hitting_general
  refine ⟨max n₀ 1, fun n hn hA => ?_⟩
  intro T root hroot q A hq hb hl
  have h1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hq' : q < 4 * n * 2 ^ Nat.sqrt n := by
    have : 2 ^ Nat.sqrt n ≤ 4 * n * 2 ^ Nat.sqrt n :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact h n (le_trans (le_max_left _ _) hn) hA root hroot q A hq' hb hl

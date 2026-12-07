-- Prove2me | solution 1 for WeaklyCoupledDP.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:23:17.872357+00:00
-- url     : https://prove2.me/submissions/07243875-d1af-4982-9797-c8cfbccf7a98

import Mathlib
import Definitions.hex_ed.hex_f8.Def_WeaklyCoupledDP_Model_optimalValue
import Definitions.hex_a3.hex_4f.Def_WeaklyCoupledDP_Model_ALPFeasible

open Finset WeaklyCoupledDP

theorem solution {N : ℕ} {S : ℕ → Fin N → Type*} {E : Type*} {Act : ℕ → Fin N → Type*}
    {L : ℕ → ℕ} [∀ t i, Fintype (S t i)] [Fintype E] (M : Model N S E Act L)
    (V : M.ValueArray) (hV : M.ALPFeasible V) :
    M.optimalValue 1 M.s₁ M.e₁ ≤ M.alpObjective V := by
  have key : ∀ k, ∀ t, t + k = M.T + 1 → 1 ≤ t → ∀ (s : ∀ i, S t i) (e : E),
      M.optimalValue t s e ≤ ∑ i, V t i (s i) e := by
    intro k
    induction k with
    | zero =>
      intro t ht _ s e
      subst ht
      simp only [Model.optimalValue, FiniteHorizonMDP.value_of_lt _ (Nat.lt_succ_self _),
        hV.1, sum_const_zero, le_refl]
    | succ k ih =>
      intro t ht h1 s e
      have htT : t ≤ M.T := by omega
      unfold Model.optimalValue
      rw [FiniteHorizonMDP.value_of_le _ htT]
      have hne := M.feasibleMDP.avail_nonempty t h1 htT (s, e)
      unfold maxOver
      rw [dif_pos hne]
      refine Finset.sup'_le _ _ fun a ha => ?_
      refine le_trans ?_ (hV.2 t h1 htT s e a ha)
      change M.reward t s e a + ∑ y : (∀ i, S (t + 1) i) × E,
          (∏ i, M.P t i (s i) e (a i) (y.1 i)) * M.Q t e y.2 *
            M.optimalValue (t + 1) y.1 y.2 ≤ _
      refine add_le_add_right ?_ _
      rw [Model.jointExp, ← Fintype.sum_prod_type']
      refine Finset.sum_le_sum fun y _ => ?_
      exact mul_le_mul_of_nonneg_left (ih (t + 1) (by omega) (by omega) y.1 y.2)
        (M.jointLaw_nonneg h1 htT s e (M.mem_feasActions.1 ha).1 y.1 y.2)
  exact key M.T 1 (by omega) le_rfl M.s₁ M.e₁

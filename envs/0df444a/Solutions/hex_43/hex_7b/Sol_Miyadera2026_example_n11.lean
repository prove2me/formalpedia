-- Prove2me | solution 1 for Miyadera2026.example_n11
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:05:55.591727+00:00
-- url     : https://prove2.me/submissions/e41b7baa-bfc7-402b-80b3-9d5100c98452

import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
open Miyadera2026 Finset

private theorem score_by_position (n : ℕ) (s : Fin n → Bool) :
    score (fun _ => 1) n s =
      ∑ i : Fin n, (((keys n).filter (fun ε => s i = ε i)).card : ℝ) := by
  classical
  simp only [score, one_mul, Finset.card_eq_sum_ones, Nat.cast_sum,
    Nat.cast_one, Finset.sum_filter]
  rw [Finset.sum_comm]

theorem solution :
    (List.finRange 11).map (W 11) = [200, 92, -52, 100, 64, 8, 64, 100, -52, 92, 200] ∧
    (keys 11).card = 144 ∧
    (List.finRange 11).map (fun i => ((keys 11).filter (fun ε => ε i = true)).card) =
      [98, 83, 67, 83, 80, 74, 80, 83, 67, 83, 98] ∧
    IsUniqueOptimal (fun _ => 1) 11 (pattern 11) := by
  have majority : ∀ i : Fin 11,
      ((keys 11).filter (fun ε => (Bool.not (pattern 11 i)) = ε i)).card <
        ((keys 11).filter (fun ε => pattern 11 i = ε i)).card := by decide
  refine ⟨by decide, by decide, by decide, ?_⟩
  classical
  intro t ht
  have opposite (i : Fin 11) (h : t i ≠ pattern 11 i) : t i = (Bool.not (pattern 11 i)) := by
    cases hti : t i <;> cases hpi : pattern 11 i <;> simp_all
  have hle (i : Fin 11) :
      ((keys 11).filter (fun ε => t i = ε i)).card ≤
        ((keys 11).filter (fun ε => pattern 11 i = ε i)).card := by
    by_cases hi : t i = pattern 11 i
    · simp [hi]
    · rw [opposite i hi]
      exact (majority i).le
  have hex : ∃ i, t i ≠ pattern 11 i := by
    by_contra h
    push_neg at h
    exact ht (funext h)
  obtain ⟨j, hj⟩ := hex
  have hlt : (∑ i : Fin 11, ((keys 11).filter (fun ε => t i = ε i)).card) <
      ∑ i : Fin 11, ((keys 11).filter (fun ε => pattern 11 i = ε i)).card := by
    apply Finset.sum_lt_sum (fun i _ => hle i)
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [opposite j hj]
    exact majority j
  rw [score_by_position, score_by_position]
  exact_mod_cast hlt

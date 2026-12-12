-- Prove2me | solution 1 for MindUploadingTheory.stable_modes_switch_unstably
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:29:09.436133+00:00
-- url     : https://prove2.me/submissions/7e5d1864-f660-4bcf-9f27-dae3ea351cd9

import Definitions.hex_33.hex_c4.Def_MUT_SwitchedDynamics
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem solution :
    let A : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i => if i = 0 then 2*x 1 else 0
    let B : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i => if i = 0 then 0 else 2*x 0
    let x0 : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    (∀ x, A (A x) = 0) ∧ (∀ x, B (B x) = 0) ∧
    (∀ t : ℕ, ((B ∘ A)^[t]) x0 1 = (4:ℝ)^t) ∧
    (∀ R : ℝ, ∃ t : ℕ, R < ((B ∘ A)^[t]) x0 1) := by
  intro A B x0
  have orbit (t : ℕ) : ((B ∘ A)^[t]) x0 1 = (4 : ℝ) ^ t := by
    induction t with
    | zero => simp [x0]
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.comp_apply, pow_succ]
      change 2 * (2 * ((B ∘ A)^[t] x0 1)) = 4 ^ t * 4
      rw [ih]
      ring
  refine ⟨?_, ?_, orbit, ?_⟩
  · intro x
    funext i
    simp [A]
  · intro x
    funext i
    simp [B]
  · intro R
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt R (show (1 : ℝ) < 4 by norm_num)
    exact ⟨t, (orbit t).symm ▸ ht⟩

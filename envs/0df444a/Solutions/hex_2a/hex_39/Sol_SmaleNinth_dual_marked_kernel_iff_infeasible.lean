-- Prove2me | solution 1 for SmaleNinth.dual_marked_kernel_iff_infeasible
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:43:27.453452+00:00
-- url     : https://prove2.me/submissions/facc9cc5-7d7e-48ef-a4f1-3f7022103524

import Definitions.hex_9c.hex_a4.Def_OAILP_Recovery_Slack
import Definitions.hex_c4.hex_b7.Def_OAILP_Specification
import Theorems.hex_6e.hex_77.Thm_Polyhedral_gale_alternative
import Mathlib.Tactic.Linarith

open Matrix OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.Recovery
open scoped Matrix

private theorem anchorEntry {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (z : Fin (m+1) → ℝ) : ((slackColumns A b)ᵀ *ᵥ z) 0 = z 0 + b ⬝ᵥ Fin.tail z := by
  change (∑ i, slackColumns A b i 0 * z i) = z 0 + ∑ i, b i * z i.succ
  rw [Fin.sum_univ_succ]
  simp [slackColumns]

private theorem otherEntry {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (z : Fin (m+1) → ℝ) (j : Fin d) : ((slackColumns A b)ᵀ *ᵥ z) j.succ = -(Aᵀ *ᵥ Fin.tail z) j := by
  change (∑ i, slackColumns A b i j.succ * z i) = -(∑ i : Fin m, A i j * z i.succ)
  rw [Fin.sum_univ_succ]
  simp [slackColumns, neg_mul, Finset.sum_neg_distrib]

theorem solution {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    (∃ z : Fin (m+1) → ℝ, (slackColumns A b)ᵀ *ᵥ z = 0 ∧ 0 ≤ z ∧ 0 < z 0) ↔
      ¬ ∃ x : Fin d → ℝ, Feasible A b x := by
  have alternative : (¬ ∃ x : Fin d → ℝ, Feasible A b x) ↔
      ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ Aᵀ *ᵥ y = 0 ∧ y ⬝ᵥ b < 0 :=
    (xor_iff_not_iff').mp (Polyhedral.gale_alternative A b)
  refine Iff.trans ?_ alternative.symm
  constructor
  · rintro ⟨z, kernel, nonnegative, positive⟩
    have norm := (anchorEntry A b z).symm.trans (congrFun kernel 0)
    refine ⟨Fin.tail z, fun i => nonnegative i.succ, funext fun j => ?_, ?_⟩
    · have atJ := (otherEntry A b z j).symm.trans (congrFun kernel j.succ)
      exact neg_eq_zero.mp atJ
    · rw [dotProduct_comm]
      change z 0 + b ⬝ᵥ Fin.tail z = 0 at norm
      linarith
  · rintro ⟨y, nonnegative, kernel, negative⟩
    have pos : 0 < -(b ⬝ᵥ y) := neg_pos.mpr (by simpa only [dotProduct_comm] using negative)
    let z : Fin (m+1) → ℝ := Fin.cons (-(b ⬝ᵥ y)) y
    have tail : Fin.tail z = y := Fin.tail_cons ..
    refine ⟨z, funext fun j => ?_, fun j => ?_, pos⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [anchorEntry, tail]
        exact neg_add_cancel _
      · rw [otherEntry, tail, kernel]
        simp
    · exact Fin.cases pos.le nonnegative j

-- Prove2me | solution 1 for MetricTSPSublinear.highly_populated_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:26:25.221173+00:00
-- url     : https://prove2.me/submissions/c079c87a-bc63-4ab4-bdc5-fca9a7bab63a

import Mathlib

theorem solution {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq κ] (cell : V → κ) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun P : κ => t ≤ ((Finset.univ.filter (fun v => cell v = P)).card : ℝ))).card : ℝ)
      ≤ Fintype.card V / t := by
  set Hp := Finset.univ.filter (fun P : κ => t ≤ ((Finset.univ.filter (fun v => cell v = P)).card : ℝ))
  have hfib : ∑ P : κ, ((Finset.univ.filter (fun v => cell v = P)).card : ℝ) = Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset κ))
      (f := cell) (fun v _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    exact_mod_cast this.symm
  have h1 : (Hp.card : ℝ) * t ≤ ∑ P ∈ Hp, ((Finset.univ.filter (fun v => cell v = P)).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun P hP => (Finset.mem_filter.1 hP).2
  have h2 : ∑ P ∈ Hp, ((Finset.univ.filter (fun v => cell v = P)).card : ℝ) ≤
      ∑ P : κ, ((Finset.univ.filter (fun v => cell v = P)).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  rw [le_div_iff₀ ht]
  linarith

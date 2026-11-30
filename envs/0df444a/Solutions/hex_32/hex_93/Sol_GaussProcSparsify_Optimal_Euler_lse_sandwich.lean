-- Prove2me | solution 1 for GaussProcSparsify.Optimal.Euler.lse_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:37:30.474441+00:00
-- url     : https://prove2.me/submissions/e6c1dbe7-afac-49d0-b615-5e8ec2ba73b3

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler

open MeasureTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

theorem solution {ι : Type} [Fintype ι] [Nonempty ι]
    (β : ℝ) (hβ : 0 < β) (x : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty x ≤ lse β x ∧
      lse β x ≤ Finset.univ.sup' Finset.univ_nonempty x + Real.log (Fintype.card ι) / β := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  set M := Finset.univ.sup' Finset.univ_nonempty x
  have hpos : 0 < ∑ i, Real.exp (β * x i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hle : ∀ i, x i ≤ M := fun i => Finset.le_sup' x (Finset.mem_univ i)
  unfold lse
  constructor
  · rw [le_div_iff₀ hβ]
    have h1 : Real.exp (β * x j) ≤ ∑ i, Real.exp (β * x i) :=
      Finset.single_le_sum (f := fun i => Real.exp (β * x i)) (fun i _ => (Real.exp_pos _).le)
        (Finset.mem_univ j)
    have := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at this
    rw [hj]; linarith
  · have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h1 : ∑ i, Real.exp (β * x i) ≤ (Fintype.card ι : ℝ) * Real.exp (β * M) := by
      calc ∑ i, Real.exp (β * x i) ≤ ∑ _i : ι, Real.exp (β * M) :=
            Finset.sum_le_sum (fun i _ => Real.exp_le_exp.2
              (mul_le_mul_of_nonneg_left (hle i) hβ.le))
        _ = _ := by simp
    have := Real.log_le_log hpos h1
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [div_le_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']
    linarith

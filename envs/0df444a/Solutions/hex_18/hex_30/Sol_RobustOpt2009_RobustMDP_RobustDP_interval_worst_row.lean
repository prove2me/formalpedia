-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_worst_row
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:56:17.879173+00:00
-- url     : https://prove2.me/submissions/c8ec2b84-441b-4a0d-96a1-6f37897e69d1

import Mathlib
import Theorems.hex_c9.hex_8b.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_row_max

theorem solution (pn δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ pn) (hδ2 : δ ≤ 1 - pn)
    (v : Fin 2 → ℝ) :
    let S : Set (Fin 2 → ℝ) := {p | |p 0 - pn| ≤ δ ∧ p 1 = 1 - p 0}
    let pstar : Fin 2 → ℝ :=
      if v 1 ≤ v 0 then ![pn + δ, 1 - (pn + δ)] else ![pn - δ, 1 - (pn - δ)]
    pstar ∈ S ∧
    IsGreatest ((fun p : Fin 2 → ℝ => ∑ j, p j * v j) '' S) (∑ j, pstar j * v j) := by
  intro S pstar
  have H := (RobustOpt2009.RobustMDP.RobustDP.interval_row_max pn δ hδ0 hδ1 hδ2 v).2.2.2
  have hval : ∑ j, pstar j * v j = pn * v 0 + (1 - pn) * v 1 + δ * |v 0 - v 1| := by
    simp only [pstar]
    split_ifs with hv
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [abs_of_nonneg (by linarith)]; ring
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [abs_of_neg (by linarith)]; ring
  have hmem : pstar ∈ S := by
    simp only [pstar, S]
    split_ifs <;> simp [abs_of_nonneg hδ0]
  exact ⟨hmem, by rw [hval]; exact H⟩

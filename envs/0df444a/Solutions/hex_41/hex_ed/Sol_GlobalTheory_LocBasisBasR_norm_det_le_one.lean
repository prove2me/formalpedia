-- Prove2me | solution 1 for GlobalTheory.LocBasisBasR.norm_det_le_one
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:39:26.744599+00:00
-- url     : https://prove2.me/submissions/b4d4ecde-2640-4f33-828a-c49164ffc986

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {K : Type*} [NormedField K] [IsUltrametricDist K] {N : ℕ} (g : Matrix (Fin N) (Fin N) K) (hg : ∀ a b, ‖g a b‖ ≤ 1) : ‖g.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro σ _
  have h1 : ∏ i, ‖g (σ i) i‖ ≤ 1 := by
    exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hg _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [Units.smul_def, h, norm_prod, h1]

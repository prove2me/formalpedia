-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.negative_jump_measure_sigma_finite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:55:19.720689+00:00
-- url     : https://prove2.me/submissions/554ec65b-d422-4a8d-856e-7b123e7ba79b

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Tactic

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hz : ν (Ici 0) = 0)
    (hfar : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ν (Iic (-δ)) < ⊤) :
    SigmaFinite ν := by
  let d := fun n : ℕ => 1/((n : ℝ)+1)
  let A := fun n => Iic (-d n) ∪ Ici (0 : ℝ)
  have hn (n : ℕ) : 0 < (n : ℝ)+1 := by positivity
  have hd (n : ℕ) : 0 < d n := div_pos zero_lt_one (hn n)
  have hd1 (n : ℕ) : d n ≤ 1 := (div_le_iff₀ (hn n)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hFin (n : ℕ) : ν (A n) < ⊤ := by
    refine (measure_union_le _ _).trans_lt ?_
    rw [hz,add_zero]
    exact hfar (d n) (hd n) (hd1 n)
  refine Measure.sigmaFinite_of_countable (countable_range A)
    (by rintro _ ⟨n,rfl⟩; exact hFin n) ?_
  ext y
  simp only [mem_sUnion,mem_range,mem_univ,iff_true]
  by_cases hy : 0 ≤ y
  · exact ⟨A 0,⟨0,rfl⟩,Or.inr hy⟩
  have hneg : 0 < -y := neg_pos.mpr (lt_of_not_ge hy)
  obtain ⟨n,hn'⟩ := exists_nat_gt (1/(-y))
  have hp := (div_lt_iff₀ hneg).mp hn'
  have hdn : d n ≤ -y := by
    apply (div_le_iff₀ (hn n)).mpr
    nlinarith
  exact ⟨A n,⟨n,rfl⟩,Or.inl (by change y ≤ -d n; linarith)⟩

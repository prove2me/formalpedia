-- Prove2me | solution 1 for Kyprianou.Ch05.finiteCountPerturbationNullRangeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:38:32.493332+00:00
-- url     : https://prove2.me/submissions/1cc440ce-d360-4cd8-8079-595ba3f8ff52

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (f : ℝ≥0 → ℝ) (N : ℝ≥0 → ℕ) (x : ℝ)
    (T : ℝ≥0) (B : ℕ) (hB : ∀ t ∈ Icc 0 T, N t ≤ B)
    (hn : volume (closure (f '' Icc 0 T)) = 0) :
    volume (closure ((fun t => f t - x * (N t : ℝ)) '' Icc 0 T)) = 0 := by
  let C := closure (f '' Icc 0 T)
  let D (i : Fin (B+1)) : Set ℝ := (fun y => y + x * (i.val : ℝ)) ⁻¹' C
  have hc : IsClosed (⋃ i, D i) := isClosed_iUnion_of_finite fun i =>
    isClosed_closure.preimage (by fun_prop)
  have hz : volume (⋃ i, D i) = 0 := by
    apply measure_iUnion_null
    intro i
    dsimp [D, C]
    rw [measure_preimage_add_right, hn]
  apply measure_mono_null (closure_minimal ?_ hc) hz
  rintro y ⟨t, ht, rfl⟩
  let i : Fin (B+1) := ⟨N t, Nat.lt_succ_of_le (hB t ht)⟩
  refine mem_iUnion.mpr ⟨i, ?_⟩
  change f t - x * (N t : ℝ) + x * (i.val : ℝ) ∈ C
  have he : f t - x * (N t : ℝ) + x * (i.val : ℝ) = f t := by
    dsimp [i]
    ring
  rw [he]
  exact subset_closure ⟨t, ht, rfl⟩


-- Prove2me | solution 1 for Kyprianou.Ch05.rightContinuousClampedDenseRangeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:21:28.434311+00:00
-- url     : https://prove2.me/submissions/ee7610b6-9713-44ce-89a1-91992910db5a

import Mathlib
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Right continuity identifies the compact-horizon closed range with clamped dense observations. -/
theorem solution
    (f : ℝ≥0 → ℝ) (grid : ℕ → ℝ≥0) (hd : DenseRange grid) (T : ℝ≥0)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t) :
    closure (f '' Icc 0 T) = closure (range (fun n => f (min (grid n) T))) := by
  apply le_antisymm
  · apply closure_minimal ?_ isClosed_closure
    rintro z ⟨t, ht, rfl⟩
    let S := Ici t ∩ range (fun n => min (grid n) T)
    have hs : t ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let e : ℝ≥0 := ⟨ε, hε.le⟩
      have he : 0 < e := hε
      obtain ⟨u, hu, k, hk⟩ := hd.inter_open_nonempty (Ioo t (t + e))
        isOpen_Ioo (nonempty_Ioo.mpr (lt_add_of_pos_right t he))
      let v := min (grid k) T
      have htv : t ≤ v := le_min (hk.symm ▸ hu.1.le) ht.2
      have hv : v < t + e := (min_le_left _ _).trans_lt (hk.symm ▸ hu.2)
      refine ⟨v, ⟨htv, ⟨k, rfl⟩⟩, ?_⟩
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (t : ℝ) ≤ v from htv))]
      have hv' : (v : ℝ) < (t : ℝ) + ε := hv
      linarith
    apply ((hr t).mono (show S ⊆ Ici t from inter_subset_left)).mem_closure hs
    rintro u ⟨_, k, rfl⟩
    exact ⟨k, rfl⟩
  · apply closure_mono
    rintro z ⟨k, rfl⟩
    exact ⟨min (grid k) T, ⟨zero_le, min_le_right _ _⟩, rfl⟩


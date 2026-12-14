-- Prove2me | solution 1 for XOSMax.section_2_removal
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:08.330074+00:00
-- url     : https://prove2.me/submissions/24129a6b-dd4b-4210-950d-6e28dfc670fd

import Mathlib
import Definitions.hex_4f.hex_e4.Def_XOSMax_IsKXOS
import Definitions.hex_f0.hex_4b.Def_XOSMax_IsMaximizerApprox

open XOSMax

theorem solution {E : Type} [Fintype E] [DecidableEq E] {k : ℕ} (f : Finset E → ℝ)
    (hf : IsKXOS k f) :
    (∀ X : Finset E, f X ≤ f (X.filter fun v => 0 < f {v})) ∧
    (∀ (α : ℝ) (Y : Finset E), 1 ≤ α →
      IsMaximizerApprox (Finset.univ.filter fun v => 0 < f {v}) α f Y →
      IsMaximizerApprox Finset.univ α f Y) ∧
    ((Finset.univ.filter fun v => 0 < f {v}) = ∅ → f ∅ = 0 ∧ ∀ X : Finset E, f X ≤ 0) ∧
    IsKXOS k fun X : Finset {v : E // 0 < f {v}} => f (X.map (Function.Embedding.subtype _)) := by
  obtain ⟨w, hw⟩ := hf
  have bound (i : Fin k) (X : Finset E) : ∑ v ∈ X, w i v ≤ f X :=
    (hw X).2 ⟨i, rfl⟩
  have remove (X : Finset E) : f X ≤ f (X.filter fun v => 0 < f {v}) := by
    obtain ⟨i, hi⟩ := (hw X).1
    refine hi.symm.le.trans (le_trans ?_ (bound i (X.filter fun v => 0 < f {v})))
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : 0 < f {v}
    · simp [hv]
    · rw [if_neg hv]
      have h : w i v ≤ f {v} := by simpa using bound i {v}
      exact h.trans (le_of_not_gt hv)
  have sub (X : Finset E) : (X.filter fun v => 0 < f {v}) ⊆
      (Finset.univ.filter fun v => 0 < f {v}) := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
  refine ⟨remove, ?_, ?_, ?_⟩
  · intro α Y hα hY
    refine ⟨Finset.subset_univ Y, fun X _ => ?_⟩
    have hscale : 0 ≤ 1 / α := one_div_nonneg.mpr (zero_le_one.trans hα)
    exact (mul_le_mul_of_nonneg_left (remove X) hscale).trans (hY.2 _ (sub X))
  · intro hempty
    have hzero : f ∅ = 0 := by
      obtain ⟨i, hi⟩ := (hw ∅).1
      simpa using hi.symm
    refine ⟨hzero, fun X => ?_⟩
    have hx : (X.filter fun v => 0 < f {v}) = ∅ :=
      Finset.Subset.antisymm (hempty ▸ sub X) (Finset.empty_subset _)
    simpa only [hx, hzero] using remove X
  · refine ⟨fun i v => w i v.val, ?_⟩
    intro X
    simpa only [Finset.sum_map, Function.Embedding.subtype_apply] using
      hw (X.map (Function.Embedding.subtype _))

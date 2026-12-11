-- Prove2me | solution 1 for Mata2024.Bridges.upperProfileAeCostConvergence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:48:54.296749+00:00
-- url     : https://prove2.me/submissions/310001fd-2dfc-4737-9113-dfdee551af7b

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (b : ℝ) (x : ℕ→ℝ) (hx : Tendsto x atTop (𝓝 b))
    (V Y : Ω×ℝ→ℝ) (f : ℝ→ℝ) (hf : Monotone f)
    (hV : ∀ A : Set ℝ, A.Countable → ∀ᵐ z ∂P.prod (volume.restrict (Ici (0:ℝ))), V z ∉ A)
    (hY : ∀ᵐ z ∂P.prod (volume.restrict (Ici (0:ℝ))), Y z ≤ b+V z) :
    ∀ᵐ z ∂P.prod (volume.restrict (Ici (0:ℝ))),
      Tendsto (fun n => f (min (x n+V z) (Y z))) atTop (𝓝 (f (Y z))) := by
  have hcount : {a : ℝ | ¬ ContinuousAt f (b + a)}.Countable := by
    have h := hf.countable_not_continuousAt
    have : {a : ℝ | ¬ ContinuousAt f (b + a)} = (fun y => y - b) '' {y | ¬ ContinuousAt f y} := by
      ext a; simp only [mem_setOf_eq, mem_image]
      constructor
      · intro ha; exact ⟨b + a, ha, by ring⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [this]; exact h.image _
  filter_upwards [hV _ hcount, hY] with z hz hyz
  rcases hyz.lt_or_eq with h | h
  · have : ∀ᶠ n in atTop, Y z ≤ x n + V z := by
      have : Tendsto (fun n => x n + V z) atTop (𝓝 (b + V z)) := hx.add_const _
      exact (this.eventually (Ici_mem_nhds h))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [this] with n hn
    rw [min_eq_right hn]
  · have hc : ContinuousAt f (Y z) := by
      by_contra hn
      apply hz
      show ¬ ContinuousAt f (b + V z)
      rwa [← h]
    have hm : Tendsto (fun n => min (x n + V z) (Y z)) atTop (𝓝 (Y z)) := by
      have : Tendsto (fun n => min (x n + V z) (Y z)) atTop (𝓝 (min (b + V z) (Y z))) :=
        (hx.add_const _).min tendsto_const_nhds
      rwa [← h, min_self] at this
    exact hc.tendsto.comp hm

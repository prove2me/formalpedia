-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_emission_slope_monotone_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:42:18.970276+00:00
-- url     : https://prove2.me/submissions/fb0c3d6e-7e0d-45cd-84c0-34fb2600bea3

import Mathlib

theorem solution {ι : Type} (a g : ι → ℝ) (ha : ∀ p, 0 < a p)
    (S S' : Finset ι) (hSS : S ⊆ S') (hS : S.Nonempty) :
    let gbar : Finset ι → ℝ := fun T => (∑ p ∈ T, g p / a p) / ∑ p ∈ T, 1 / a p
    let V : Finset ι → ℝ := fun T => ∑ p ∈ T, (g p - gbar T) ^ 2 / a p
    (∀ c : ℝ, ∑ p ∈ S, (g p - c) ^ 2 / a p = V S + (c - gbar S) ^ 2 * ∑ p ∈ S, 1 / a p) ∧
    V S ≤ V S' := by
  intro gbar V
  have hpa : ∀ (T : Finset ι), T.Nonempty → ∀ c : ℝ,
      ∑ p ∈ T, (g p - c) ^ 2 / a p = V T + (c - gbar T) ^ 2 * ∑ p ∈ T, 1 / a p := by
    intro T hT c
    have hA : 0 < ∑ p ∈ T, 1 / a p :=
      Finset.sum_pos (fun p _ => by have := ha p; positivity) hT
    have hgb : gbar T * ∑ p ∈ T, 1 / a p = ∑ p ∈ T, g p / a p := by
      show (∑ p ∈ T, g p / a p) / (∑ p ∈ T, 1 / a p) * ∑ p ∈ T, 1 / a p = _
      field_simp
    have e : ∑ p ∈ T, (g p - c) ^ 2 / a p = ∑ p ∈ T, ((g p - gbar T) ^ 2 / a p +
        2 * (gbar T - c) * (g p / a p) - 2 * (gbar T - c) * gbar T * (1 / a p) +
        (gbar T - c) ^ 2 * (1 / a p)) :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    show V T + 2 * (gbar T - c) * ∑ p ∈ T, g p / a p - 2 * (gbar T - c) * gbar T * ∑ p ∈ T, 1 / a p
      + (gbar T - c) ^ 2 * ∑ p ∈ T, 1 / a p = _
    rw [← hgb]
    ring
  refine ⟨hpa S hS, ?_⟩
  have hS' : S'.Nonempty := hS.mono hSS
  -- `V S ≤ ∑_{S} (g - ḡ_{S'})²/a ≤ ∑_{S'} (g - ḡ_{S'})²/a = V S'`
  have h1 : V S ≤ ∑ p ∈ S, (g p - gbar S') ^ 2 / a p := by
    rw [hpa S hS (gbar S')]
    have : 0 ≤ (gbar S' - gbar S) ^ 2 * ∑ p ∈ S, 1 / a p :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ => by have := ha p; positivity)
    linarith
  have h2 : ∑ p ∈ S, (g p - gbar S') ^ 2 / a p ≤ ∑ p ∈ S', (g p - gbar S') ^ 2 / a p :=
    Finset.sum_le_sum_of_subset_of_nonneg hSS fun p _ _ => by have := ha p; positivity
  exact h1.trans h2

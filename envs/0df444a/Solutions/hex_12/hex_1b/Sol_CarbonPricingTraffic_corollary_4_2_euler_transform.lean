-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_2_euler_transform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:52:33.349511+00:00
-- url     : https://prove2.me/submissions/002f5baf-f1aa-49be-bf62-38e72ead161d

import Mathlib

theorem solution {P : Type} [Fintype P] (Ψ : (P → ℝ) → ℝ)
    (DΨ : (P → ℝ) → ((P → ℝ) →L[ℝ] ℝ)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hD : ∀ x, HasFDerivAt Ψ (DΨ x) x)
    (hhom : ∀ α : ℝ, 0 < α → ∀ x, Ψ (α • x) = α ^ κ * Ψ x) :
    (∀ x, DΨ x x = κ * Ψ x) ∧ (κ = 0 → ∀ x, Ψ x = Ψ 0) ∧
    ∃ a b : ℝ, 0 < a ∧ ∀ x, a * Ψ x + b = DΨ x x := by
  have euler : ∀ x, DΨ x x = κ * Ψ x := by
    intro x
    have hs : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).smul_const x
    have h1 : HasDerivAt (fun t : ℝ => Ψ (t • x)) (DΨ x x) 1 := by
      have hD1 : HasFDerivAt Ψ (DΨ x) ((fun t : ℝ => t • x) 1) := by simpa using hD x
      have := hD1.comp_hasDerivAt 1 hs
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun t : ℝ => t ^ κ * Ψ x) (κ * Ψ x) 1 := by
      have := (Real.hasDerivAt_rpow_const (x := 1) (p := κ) (Or.inl one_ne_zero)).mul_const (Ψ x)
      simpa using this
    have heq : (fun t : ℝ => Ψ (t • x)) =ᶠ[nhds 1] fun t => t ^ κ * Ψ x := by
      filter_upwards [lt_mem_nhds one_pos] with t ht using hhom t ht x
    exact h1.unique (h2.congr_of_eventuallyEq heq)
  have const : κ = 0 → ∀ x, Ψ x = Ψ 0 := by
    intro h0 x
    have hlim : Filter.Tendsto (fun α : ℝ => Ψ (α • x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Ψ 0)) := by
      have hc : Filter.Tendsto (fun α : ℝ => α • x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have : Filter.Tendsto (fun α : ℝ => α • x) (nhds 0) (nhds 0) :=
          (continuous_id.smul continuous_const).tendsto' 0 0 (by simp)
        exact this.mono_left nhdsWithin_le_nhds
      exact (hD 0).continuousAt.tendsto.comp hc
    have hev : (fun α : ℝ => Ψ (α • x)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => Ψ x := by
      filter_upwards [self_mem_nhdsWithin] with α hα
      rw [hhom α hα x, h0, Real.rpow_zero, one_mul]
    have hlim' := hlim.congr' hev
    exact (tendsto_nhds_unique tendsto_const_nhds hlim').symm ▸ rfl
  refine ⟨euler, const, ?_⟩
  rcases hκ.lt_or_eq with hpos | hzero
  · exact ⟨κ, 0, hpos, fun x => by rw [euler x]; ring⟩
  · refine ⟨1, -Ψ 0, one_pos, fun x => ?_⟩
    rw [euler x, ← hzero, const hzero.symm x]
    ring

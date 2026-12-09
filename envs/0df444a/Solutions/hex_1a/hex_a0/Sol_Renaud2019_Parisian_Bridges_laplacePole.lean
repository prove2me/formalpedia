-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.laplacePole
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:59:17.39962+00:00
-- url     : https://prove2.me/submissions/bbb8abde-6e7e-4aeb-980f-3099ebbeb260

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (ψ W : ℝ → ℝ) (α q : ℝ)
    (hC : ContinuousWithinAt ψ (Ioi α) α) (hα : ψ α = q)
    (hDom : ∀ s > α, q < ψ s)
    (hL : ∀ s > α, (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x) = (ψ s-q)⁻¹) :
    ∀ C : ℝ, ∃ s > α, C < (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x) := by
  intro C
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right C 1)
  have ht : Tendsto ψ (𝓝[>] α) (𝓝 q) := hα ▸ hC
  have hSmall : ∀ᶠ s in 𝓝[>] α, ψ s < q+D⁻¹ :=
    ht.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (inv_pos.mpr hD)))
  have hGreat : ∀ᶠ s in 𝓝[>] α, α < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hsD⟩ := (hGreat.and hSmall).exists
  have hP : 0 < ψ s-q := sub_pos.mpr (hDom s hs)
  have hB : ψ s-q < D⁻¹ := by linarith
  refine ⟨s, hs, (le_max_left C 1).trans_lt ?_⟩
  rw [hL s hs]
  exact (lt_inv_comm₀ hD hP).2 hB

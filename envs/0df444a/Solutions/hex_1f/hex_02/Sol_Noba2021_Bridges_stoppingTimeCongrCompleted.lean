-- Prove2me | solution 1 for Noba2021.Bridges.stoppingTimeCongrCompleted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:40:27.409774+00:00
-- url     : https://prove2.me/submissions/ae06d123-19d6-48ea-93c2-65d341b5cc32

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (h : τ =ᵐ[P] σ) : IsStoppingTime F σ := by
  intro t
  let A := {ω | τ ω ≤ (t:WithTop ℝ≥0)}
  let B := {ω | σ ω ≤ (t:WithTop ℝ≥0)}
  have hm : MeasurableSet[F t] A := hτ t
  obtain ⟨N,hN,hNm,hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hc : ∀ Z : Set Ω, Z ⊆ N → MeasurableSet[F t] Z := by
    intro Z hZ
    rw [M.natural t]
    exact MeasurableSpace.le_def.mp le_sup_right _
      (MeasurableSpace.measurableSet_generateFrom ⟨N,hNm,hNz,hZ⟩)
  have hAB : A \ B ⊆ N := by
    intro ω hω
    apply hN
    exact fun he => hω.2 (show σ ω ≤ (t:WithTop ℝ≥0) from he ▸ (hω.1 : τ ω ≤ (t:WithTop ℝ≥0)))
  have hBA : B \ A ⊆ N := by
    intro ω hω
    apply hN
    exact fun he => hω.2 (show τ ω ≤ (t:WithTop ℝ≥0) from he.symm ▸ (hω.1 : σ ω ≤ (t:WithTop ℝ≥0)))
  change MeasurableSet[F t] B
  have heq : B = (A \ (A \ B)) ∪ (B \ A) := by
    ext ω
    simp only [mem_union,mem_diff]
    tauto
  rw [heq]
  exact (hm.diff (hc _ hAB)).union (hc _ hBA)

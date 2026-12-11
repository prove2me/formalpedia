-- Prove2me | Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
-- name    : SingularityLab_C2Context_Geometry_Spacetime
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:05:18.69869+00:00
-- url     : https://prove2.me/theorems/14f8c903-b501-5523-a758-6fd114b473c8
-- title:
--   Smooth chart transition and tangent-map compatibility
-- statement:
--   For two legal charts of the same smooth charted carrier, the transition map is the actual composition of their coordinate maps. Its retained compatibility lemmas give the specified differentiability and invertibility statements on the legal overlap.
--
--   The four-dimensional coordinate dimension instance is also retained. These constructions support transport of actual tangent-coordinate readings.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/Spacetime.lean, retained declarations within lines 99–258. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/Spacetime.lean#L99-L258. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric











end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- Transition map between two charts (from `e`-coordinates to `e'`-coordinates). -/
def transition (e e' : OpenPartialHomeomorph X E) : OpenPartialHomeomorph E E := e.symm ≫ₕ e'

variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem transition_contDiffOn {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) :
    ContDiffOn ℝ (⊤ : ℕ∞) (transition e e') (transition e e').source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (transition e e').symm (transition e e').target := by
  have h := (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simpa [contDiffPregroupoid, transition] using h

theorem transition_contDiffAt {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (transition e e') y :=
  (transition_contDiffOn he he').1.contDiffAt ((transition e e').open_source.mem_nhds hy)

/-- The derivative of a smooth transition is invertible. -/
theorem transition_isInvertible {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    (fderiv ℝ (transition e e') y).IsInvertible := by
  set τ := transition e e'
  have hτ : DifferentiableAt ℝ τ y := (transition_contDiffAt he he' hy).differentiableAt (by simp)
  have hτy : τ y ∈ τ.target := τ.map_source hy
  have hσ : DifferentiableAt ℝ τ.symm (τ y) :=
    ((transition_contDiffOn he he').2.contDiffAt (τ.open_target.mem_nhds hτy)).differentiableAt
      (by simp)
  -- `τ.symm ∘ τ = id` near `y` and `τ ∘ τ.symm = id` near `τ y`
  have h1 : (fun z => τ.symm (τ z)) =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset (τ.open_source.mem_nhds hy) fun z hz => τ.left_inv hz
  have h2 : (fun z => τ (τ.symm z)) =ᶠ[𝓝 (τ y)] id :=
    Filter.mem_of_superset (τ.open_target.mem_nhds hτy) fun z hz => τ.right_inv hz
  have d1 : (fderiv ℝ τ.symm (τ y)).comp (fderiv ℝ τ y) = ContinuousLinearMap.id ℝ E := by
    have := (hσ.hasFDerivAt.comp y hτ.hasFDerivAt).fderiv
    rw [← fderiv_id (𝕜 := ℝ) (x := y), ← h1.fderiv_eq]
    exact this.symm
  have d2 : (fderiv ℝ τ y).comp (fderiv ℝ τ.symm (τ y)) = ContinuousLinearMap.id ℝ E := by
    have hτ' : DifferentiableAt ℝ τ (τ.symm (τ y)) := by rw [τ.left_inv hy]; exact hτ
    have := (hτ'.hasFDerivAt.comp (τ y) hσ.hasFDerivAt).fderiv
    rw [τ.left_inv hy] at this
    rw [← fderiv_id (𝕜 := ℝ) (x := τ y), ← h2.fderiv_eq]
    exact this.symm
  exact ContinuousLinearMap.IsInvertible.of_inverse d2 d1



namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]


















end LorentzSpacetime



instance : Fact (Module.finrank ℝ Minkowski.E4 = 4) := ⟨Minkowski.finrank_E4⟩



end SingularityLab.Geometry



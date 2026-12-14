-- Prove2me | solution 1 for RicciSolitons4D.einstein_is_shrinking_soliton
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:01:32.27103+00:00
-- url     : https://prove2.me/submissions/bf94bae8-6556-43db-98d2-1ce7c23bbaed

import Mathlib
import Definitions.hex_a3.hex_29.Def_RicciSolitons4D_Defs
open RicciSolitons4D

open Bundle
open scoped Bundle ContDiff Manifold

theorem solution
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace Model4 M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
      [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
      [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
        (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (hE : IsEinstein M) (μ : ℝ) (hμ : 0 < μ)
    (hric : ∀ (p : M) (j k : Fin 4), ricciInChart M p j k (extChartAt (𝓘(ℝ, Model4)) p p) = μ * metricInChart M p (extChartAt (𝓘(ℝ, Model4)) p p) j k) :
    IsGradientShrinkingRicciSoliton M (fun _ => 0) μ := by
  have hF : ∀ (c : ℝ) (p : M), funInChart M (fun _ => c) p = fun _ => c := fun c p => funext fun _ => rfl
  have hP : ∀ (c : ℝ) (i : Fin 4), partialDeriv (fun _ : Model4 => c) i = fun _ => 0 := by
    intro c i; funext y; simp [partialDeriv]
  refine ⟨contMDiff_const, hμ, fun p j k => ?_⟩
  simp only
  rw [← hric p j k]
  simp only [hessianInChart, hF, hP]
  simp [partialDeriv]



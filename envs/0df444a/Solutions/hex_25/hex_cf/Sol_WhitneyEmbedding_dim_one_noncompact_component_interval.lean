-- Prove2me | solution 1 for WhitneyEmbedding.dim_one_noncompact_component_interval
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:33:23.161209+00:00
-- url     : https://prove2.me/submissions/ea2366cd-32fb-44dd-b172-2342125da869
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b2.hex_ed.Thm_WhitneyEmbedding_dim_one_component_arc_or_circle
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem solution
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M]
    (C : Set M) (hC : IsClopen C) (hCc : IsConnected C) (hCk : ¬ IsCompact C) :
    ∃ ψ : M → ℝ,
      ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ MapsTo ψ C (Ioo (-1) 1) ∧
      IsEmbedding (C.restrict ψ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y) := by
  rcases WhitneyEmbedding.dim_one_component_arc_or_circle C hC hCc with
    ⟨ψ, hψ, himg, hemb, hd⟩ | ⟨ψ, hψ, himg, hemb, -⟩
  · exact ⟨ψ, hψ, fun y hy => by rw [← himg]; exact mem_image_of_mem ψ hy, hemb, hd⟩
  · -- a circle is compact, being homeomorphic to `S¹`
    exfalso
    apply hCk
    have hr : range (C.restrict ψ) = ψ '' C := by
      ext z; simp only [mem_range, Subtype.exists, mem_image]
      exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, h⟩, fun ⟨a, b, h⟩ => ⟨a, b, h⟩⟩
    rw [isCompact_iff_isCompact_univ, hemb.isCompact_iff, image_univ, hr, himg]
    exact isCompact_sphere 0 1

-- Prove2me | solution 1 for WhitneyEmbedding.residual_linear_comp_self_transverse_of_le
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:13:32.134727+00:00
-- url     : https://prove2.me/submissions/27eaa40b-f15b-4338-9cca-be1c03448e9a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2d.hex_b1.Thm_WhitneyEmbedding_self_transverse_bad_linear_maps_critical_value_cover
import Theorems.hex_d3.hex_f5.Thm_WhitneyEmbedding_residual_regular_value_of_equidim
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem solution (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G) (hGi : Injective G) (k : ℕ) (hk : 2 * n ≤ k) :
    ∀ᶠ (L : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))) in residual (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
      ∀ x y, x ≠ y → (L ∘ G) x = (L ∘ G) y →
        Submodule.span ℝ
          ((Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) x) ∪
            Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) y) :
              Set (EuclideanSpace ℝ (Fin k)))) = ⊤ := by
  obtain ⟨f, U, hU, hf, hcov⟩ :=
    WhitneyEmbedding.self_transverse_bad_linear_maps_critical_value_cover n N G hG hGi k hk
  have hreg : ∀ᶠ (L : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))) in residual (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
      ∀ i, ∀ z ∈ U i, f i z = L → Surjective (fderiv ℝ (f i) z) := by
    rw [eventually_countable_forall]
    exact fun i => WhitneyEmbedding.residual_regular_value_of_equidim (f i) (U i) (hU i) (hf i)
  filter_upwards [hreg] with L hL x y hxy hfxy
  by_contra hspan
  obtain ⟨i, z, hz, hcrit, hzL⟩ := hcov L ⟨x, y, hxy, hfxy, hspan⟩
  exact hcrit (hL i z hz hzL)

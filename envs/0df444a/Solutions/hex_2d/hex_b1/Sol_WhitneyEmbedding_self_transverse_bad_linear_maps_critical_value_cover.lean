-- Prove2me | solution 1 for WhitneyEmbedding.self_transverse_bad_linear_maps_critical_value_cover
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:55:43.913922+00:00
-- url     : https://prove2.me/submissions/1ec04972-e048-42f1-90a1-d3cb1f88b0a6

import Theorems.hex_37.hex_d5.Thm_WhitneyEmbedding_countable_chart_representatives
import Theorems.hex_a9.hex_52.Thm_WhitneyEmbedding_local_self_transverse_critical_value_cover
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem solution (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G) (hGi : Injective G) (k : ℕ) (hk : 2 * n ≤ k) :
    ∃ (f : ℕ → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) →
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)))
      (U : ℕ → Set (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (f i) (U i)) ∧
      ∀ L : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
        (∃ x y, x ≠ y ∧ (L ∘ G) x = (L ∘ G) y ∧
          Submodule.span ℝ
          ((Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) x) ∪
            Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) y) :
              Set (EuclideanSpace ℝ (Fin k)))) ≠ ⊤) →
        ∃ i, ∃ z ∈ U i, ¬ Surjective (fderiv ℝ (f i) z) ∧ f i z = L := by
  -- Step 1: countably many Euclidean chart representatives of `G`
  obtain ⟨g, V, hV, hg, hrep⟩ := WhitneyEmbedding.countable_chart_representatives n N G hG
  -- Step 2: the local cover for every pair of charts
  choose f U hU hf hcov using fun p : ℕ × ℕ =>
    WhitneyEmbedding.local_self_transverse_critical_value_cover n N (g p.1) (g p.2)
      (V p.1) (V p.2) (hV p.1) (hV p.2) (hg p.1) (hg p.2) k hk
  -- Step 3: reindex `(ℕ × ℕ) × ℕ` by `ℕ`
  let idx : ℕ → (ℕ × ℕ) × ℕ := fun i => (Nat.unpair (Nat.unpair i).1, (Nat.unpair i).2)
  refine ⟨fun i => f (idx i).1 (idx i).2, fun i => U (idx i).1 (idx i).2,
    fun i => hU _ _, fun i => hf _ _, ?_⟩
  rintro L ⟨x, y, hxy, hLxy, hspan⟩
  -- chain rule: the tangent image of `L ∘ G` is `L` applied to that of `G`
  have hchain : ∀ z : M, (Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) z) :
      Set (EuclideanSpace ℝ (Fin k))) = L '' Set.range (mfderiv (𝓡 n) (𝓡 N) G z) := by
    intro z
    have hc := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 N) (I'' := 𝓡 k) z
      (L.mdifferentiableAt) (hG.mdifferentiableAt (by simp))
    have key : ∀ v, mfderiv (𝓡 n) (𝓡 k) (⇑L ∘ G) z v = L (mfderiv (𝓡 n) (𝓡 N) G z v) := by
      intro v; rw [hc]; simp [L.mfderiv_eq]; rfl
    ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, (key v).symm⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, key v⟩
  obtain ⟨j₁, a, ha, hga, hra⟩ := hrep x
  obtain ⟨j₂, b, hb, hgb, hrb⟩ := hrep y
  obtain ⟨i, z, hz, hcrit, hfz⟩ := hcov (j₁, j₂) L a b ha hb
    (by rw [hga, hgb]; exact fun h => hxy (hGi h))
    (by rw [hga, hgb]; exact hLxy)
    (by rw [hra, hrb, ← hchain, ← hchain]; exact hspan)
  refine ⟨Nat.pair (Nat.pair j₁ j₂) i, z, ?_, ?_, ?_⟩ <;>
    simpa [idx, Nat.unpair_pair] using ‹_›

-- Prove2me | solution 1 for LawLocalComp.lemma_2_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T18:04:57.443216+00:00
-- url     : https://prove2.me/submissions/aad904e9-f211-4dcd-9a81-1be15b796514
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_98.hex_da.Thm_LawLocalComp_lemma_2_5_a
import Theorems.hex_bb.hex_f6.Thm_LawLocalComp_lemma_2_5_c

theorem solution :
    (∀ (f : ℝ → ℝ) (x₀ w κ : ℝ), 0 < w → DifferentiableOn ℝ f (Set.Icc x₀ (x₀ + w)) →
      DifferentiableOn ℝ (derivWithin f (Set.Icc x₀ (x₀ + w))) (Set.Icc x₀ (x₀ + w)) →
      (∀ x ∈ Set.Icc x₀ (x₀ + w),
        κ ≤ derivWithin (derivWithin f (Set.Icc x₀ (x₀ + w))) (Set.Icc x₀ (x₀ + w)) x) →
      ∀ α₀ α₁ : ℝ, ∃ x ∈ Set.Icc x₀ (x₀ + w), κ * w ^ 2 / 16 ≤ |f x - (α₀ + α₁ * x)|) ∧
    (∀ (H : ℝ → ℝ) (u w v : ℝ), 0 < u → u < w → w < v →
      (∃ α₀ α₁ : ℝ, ∀ x ∈ Set.Icc u v, H x = α₀ + α₁ * x) → (∀ x ∈ Set.Icc u v, 0 ≤ H x) →
      H w ≤ H u + (w / v) * H v) ∧
    (∀ s c C : ℝ, 0 < s → 0 < c → 0 < C → ∃ c' : ℝ, 0 < c' ∧
      ∀ M : ℕ, 1 ≤ M → ∀ (H : ℝ → ℝ) (p : ℕ) (I : Fin p → ℝ × ℝ),
        Set.Icc (1 : ℝ) M ⊆ ⋃ i, Set.Icc (I i).1 (I i).2 →
        (∀ i, ∃ α₀ α₁ : ℝ, ∀ x ∈ Set.Icc (I i).1 (I i).2, H x = α₀ + α₁ * x) →
        (∀ k : ℕ, 1 ≤ k → k ≤ M →
          c * Real.logb 2 k ^ s ≤ H k ∧ H k ≤ C * Real.logb 2 k ^ s) →
        c' * Real.log (Real.log (M + 2)) ≤ p) := by
  refine ⟨fun f x₀ w κ hw h1 h2 h3 α₀ α₁ => LawLocalComp.lemma_2_5_a f x₀ w κ hw h1 h2 h3 α₀ α₁, ?_,
    fun s c C hs hc hC => LawLocalComp.lemma_2_5_c s c C hs hc hC⟩
  intro H u w v hu huw hwv ⟨a, b, hab⟩ hnn
  have hv : 0 < v := by linarith
  have hHu := hab u ⟨le_refl _, by linarith⟩
  have hHv := hab v ⟨by linarith, le_refl _⟩
  have hHw := hab w ⟨by linarith, by linarith⟩
  have n1 := hnn u ⟨le_refl _, by linarith⟩
  have n2 := hnn v ⟨by linarith, le_refl _⟩
  rw [hHw, hHu, hHv] at *
  rw [← sub_nonneg]
  have hvu : 0 < v - u := by linarith
  have key : a + b * u + w / v * (a + b * v) - (a + b * w) = ((w - u) / (v - u)) * (a + b * u) + (u * (v - w) / (v * (v - u))) * (a + b * v) := by
    field_simp; ring
  rw [key]
  have h1 : 0 ≤ (w - u) / (v - u) := div_nonneg (by linarith) hvu.le
  have h2 : 0 ≤ u * (v - w) / (v * (v - u)) := div_nonneg (mul_nonneg hu.le (by linarith)) (by positivity)
  have := mul_nonneg h1 n1
  have := mul_nonneg h2 n2
  linarith

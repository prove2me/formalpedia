-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.markedProductIntegralOfClockAgreement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:17:22.979795+00:00
-- url     : https://prove2.me/submissions/174fc10d-1cfa-4892-be99-36c0c8d13a8a

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Trim

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

/-- Passing from a restricted sigma-algebra to the ambient physical
    sigma-algebra preserves nonnegative marked integrals whenever the
    two clock measures agree on the smaller measurable sets. -/
theorem solution {A B : Type} (m₀ m₁ : MeasurableSpace A)
    [mB : MeasurableSpace B] (h : m₀ ≤ m₁)
    (μ₀ : @Measure A m₀) (μ₁ : @Measure A m₁)
    (ν : Measure B) [SFinite ν]
    (hμ : ∀ S : Set A, MeasurableSet[m₀] S → μ₀ S = μ₁ S)
    (g : A × B → ℝ≥0∞) (hg : Measurable[m₀.prod mB] g) :
    @lintegral (A × B) (m₀.prod mB) (@Measure.prod A B m₀ mB μ₀ ν) g =
      @lintegral (A × B) (m₁.prod mB) (@Measure.prod A B m₁ mB μ₁ ν) g := by
  have htrim : μ₀ = μ₁.trim h := by
    apply @Measure.ext A m₀
    intro S hS
    rw [hμ S hS, trim_measurableSet_eq h hS]
  have hp : m₀.prod mB ≤ m₁.prod mB := by
    change m₀.comap Prod.fst ⊔ mB.comap Prod.snd ≤
      m₁.comap Prod.fst ⊔ mB.comap Prod.snd
    exact sup_le_sup (MeasurableSpace.comap_mono h) le_rfl
  have hg' : Measurable[m₁.prod mB] g := hg.mono hp le_rfl
  let G : A → ℝ≥0∞ := fun a => ∫⁻ b, g (a,b) ∂ν
  have hG : Measurable[m₀] G := by
    letI : MeasurableSpace A := m₀
    exact hg.lintegral_prod_right' (ν := ν)
  have hSmall :
      @lintegral (A × B) (m₀.prod mB) (@Measure.prod A B m₀ mB μ₀ ν) g =
        @lintegral A m₀ μ₀ G := by
    letI : MeasurableSpace A := m₀
    exact lintegral_prod g hg.aemeasurable
  have hLarge :
      @lintegral (A × B) (m₁.prod mB) (@Measure.prod A B m₁ mB μ₁ ν) g =
        @lintegral A m₁ μ₁ G := by
    letI : MeasurableSpace A := m₁
    exact lintegral_prod g hg'.aemeasurable
  rw [hSmall, hLarge, htrim, lintegral_trim h hG]

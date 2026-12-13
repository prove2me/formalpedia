-- Prove2me | solution 1 for KLP2012.Bridges.completeGeneratorDrivers
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:58:48.576029+00:00
-- url     : https://prove2.me/submissions/414944e4-65d8-43d8-ada5-1757ced00ef4

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_c5.hex_0f.Thm_KLP2012_Bridges_completeRefractionDriver
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false
universe u

theorem solution {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : KLP2012.Standing X δ) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (Q : Measure Ω')
      (G : Filtration ℝ≥0 m')
      (A Y : SpectrallyNegativeLevy Q G),
      RiskModel A ∧ RiskModel Y ∧
      A.ψ = X.ψ ∧ (∀ θ, Y.ψ θ = X.ψ θ-δ*θ) ∧
      A.σ = X.σ ∧ Y.σ = X.σ ∧ A.ν = X.ν ∧ Y.ν = X.ν ∧
      A.c = X.c ∧ Y.c = X.c-δ := by
  obtain ⟨Ω',m',Q,f,G,A,_,hG,hN,_,_,hΨ,hσ,hν,hd⟩ :=
    KLP2012.Bridges.completeRefractionDriver X
  obtain ⟨Y,_,hσY,hνY,hΨY,hdY⟩ := RefractedLevy2010.Bridges.subtractDeterministicDrift A δ
  have hcA : A.c=X.c := by
    rw [SpectrallyNegativeLevy.drift,SpectrallyNegativeLevy.drift,hν] at hd
    linarith
  have hcY : Y.c=X.c-δ := by
    rw [SpectrallyNegativeLevy.drift,SpectrallyNegativeLevy.drift,hνY,hν,hcA] at hdY
    linarith
  have hBA : A.BoundedVariation ↔ X.BoundedVariation := by
    unfold SpectrallyNegativeLevy.BoundedVariation
    rw [hσ,hν]
  have hBY : Y.BoundedVariation ↔ X.BoundedVariation := by
    unfold SpectrallyNegativeLevy.BoundedVariation
    rw [hσY,hνY,hσ,hν]
  have hmA : ¬ A.HasMonotonePaths := by
    intro h
    exact hX.1 ⟨hBA.mp h.1,by simpa only [hd,hν] using h.2⟩
  have hmY : ¬ Y.HasMonotonePaths := by
    intro h
    have hBX := hBY.mp h.1
    rcases h.2 with hn|hz
    · rw [hdY,hd] at hn
      linarith [hδ.2 hBX]
    · exact hX.1 ⟨hBX,Or.inr (by simpa only [hνY,hν] using hz)⟩
  exact ⟨Ω',m',Q,G,A,Y,⟨hmA,hG,hN⟩,⟨hmY,hG,hN⟩,hΨ,
    fun θ=>by rw [hΨY,hΨ],hσ,hσY.trans hσ,hν,hνY.trans hν,hcA,hcY⟩

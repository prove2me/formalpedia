-- Prove2me | solution 1 for KLP2012.corollary1_threshold_boundary_corrected
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:14:27.797307+00:00
-- url     : https://prove2.me/submissions/0c27f626-b494-4728-84bf-748251b771b9

import Mathlib
import Theorems.hex_85.hex_8c.Thm_KLP2012_lemma3_threshold_boundary_corrected
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a) :
    IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ) ∧
      bStar Wtilde W q δ φ ≤ a ∧
      (0 < a → bStar Wtilde W q δ φ < a) ∧
      (bStar Wtilde W q δ φ > 0 ↔
        ((0 < X.σ ∧ φ < 2*δ/X.σ ^ 2) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) < ⊤ ∧
           φ < δ*((X.ν (Iio (0 : ℝ))).toReal+q) /
             (X.drift*(X.drift-δ))) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) = ⊤))) := by
  have H := KLP2012.lemma3_threshold_boundary_corrected X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha
  exact ⟨H.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.2.2.2⟩

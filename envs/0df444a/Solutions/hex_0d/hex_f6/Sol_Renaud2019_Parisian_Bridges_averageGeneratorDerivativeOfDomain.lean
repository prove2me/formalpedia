-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.averageGeneratorDerivativeOfDomain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:02:22.696991+00:00
-- url     : https://prove2.me/submissions/7d840ecb-5b25-4ef9-a673-90461d984cbe

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_62.hex_2f.Thm_Renaud2019_Parisian_Bridges_generatorCommutesPositiveShiftAverage
import Theorems.hex_7b.hex_02.Thm_Renaud2019_Parisian_Bridges_primitiveDerivativeUnderShiftAverage
import Theorems.hex_16.hex_52.Thm_Renaud2019_Parisian_Bridges_smoothedGeneratorDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g ρ : ℝ → ℝ) (ε x : ℝ) (S : Set ℝ)
    (hx : x ∈ S) (hS : S ∈ 𝓝 x)
    (hρ : Measurable ρ) (hρI : IntegrableOn ρ (Ioo 0 ε))
    (hF : ∀ y, HasDerivAt F (g y) y) (hg : Measurable g)
    (MF : ℝ≥0) (hLF : LipschitzWith MF F)
    (hFi : ∀ y, IntegrableOn (fun t => ρ t*F (y+t)) (Ioo 0 ε))
    (hgi : ∀ y, IntegrableOn (fun t => ρ t*g (y+t)) (Ioo 0 ε))
    (hGauss : L.σ ≠ 0 → ∃ M : ℝ≥0, LipschitzWith M g ∧ ∀ y ≠ 0, DifferentiableAt ℝ g y)
    (hσi : ∀ y ∈ S, IntegrableOn (fun t => ρ t*(L.σ^2/2*iteratedDeriv 2 F (y+t))) (Ioo 0 ε))
    (hJ : ∀ y ∈ S, Integrable
      (fun z : ℝ × ℝ => ρ z.2*SpectrallyNegativeLevy.generatorIntegrand F (y+z.2) z.1)
      ((L.ν.restrict (Iio (0:ℝ))).prod ((volume : Measure ℝ).restrict (Ioo 0 ε))))
    (hν : SFinite (L.ν.restrict (Iio (0:ℝ)))) :
    let A (f : ℝ → ℝ) (y : ℝ) := ∫ t in Ioo 0 ε, ρ t*f (y+t)
    ContDiff ℝ 2 (A g) →
    L.GeneratorIntegrable (A F) x →
    (∃ w, IntegrableOn w (Iio (0:ℝ)) L.ν ∧
      ∀ y ∈ S, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand (A g) y z‖ ≤ w z) →
    HasDerivAt (A (L.generator F)) (L.generator (A g) x) x := by
  dsimp only
  intro hAg hIF ⟨w,hw,hWB⟩
  let A (f : ℝ → ℝ) (y : ℝ) := ∫ t in Ioo 0 ε, ρ t*f (y+t)
  have he (y : ℝ) := Renaud2019.Parisian.Bridges.primitiveDerivativeUnderShiftAverage
    F g ρ ε y hρ hρI hF hg MF hLF hFi
  have hFg : deriv F = g := funext (fun z => (hF z).deriv)
  have hSmooth (y : ℝ) (hy : y ∈ S) : L.generator (A F) y = A (L.generator F) y := by
    refine Renaud2019.Parisian.Bridges.generatorCommutesPositiveShiftAverage L F ρ ε y
      hFi (by rw [hFg]; exact hgi y) (hσi y hy) (hJ y hy) hν
      (congrFun (he y).2.1 y) ?_
    by_cases h : L.σ = 0
    · simp [h]
    · obtain ⟨M,hM,hd⟩ := hGauss h
      rw [(he y).2.2 M hM hgi hd]
      change L.σ^2/2*(∫ t in Ioo 0 ε, ρ t*iteratedDeriv 2 F (y+t)) =
        ∫ t in Ioo 0 ε, ρ t*(L.σ^2/2*iteratedDeriv 2 F (y+t))
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => mul_left_comm _ _ _)
  have hE : A (L.generator F) =ᶠ[𝓝 x] L.generator (A F) := by
    filter_upwards [hS] with y hy
    exact (hSmooth y hy).symm
  exact Renaud2019.Parisian.Bridges.smoothedGeneratorDerivative L (A F) (A g)
    (A (L.generator F)) x S hx hS (he x).1 hAg hE hIF w hw hWB

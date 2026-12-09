-- Prove2me | solution 1 for Noba2021.Bridges.actualBoundedVariation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:24:55.585009+00:00
-- url     : https://prove2.me/submissions/1d3f4314-2fad-41c4-b426-2365b59f0bb9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5c.hex_4d.Thm_Noba2021_Bridges_actualTripletAdapter
import Theorems.hex_7c.hex_26.Thm_Noba2021_Bridges_smallJumpVariationCriterion
import Theorems.hex_a5.hex_7c.Thm_Kyprianou_Ch02_levyBoundedVariationSufficiencyV1
import Theorems.hex_6f.hex_36.Thm_Kyprianou_Ch02_levyBVForcesFirstJumpMomentV1
import Theorems.hex_e5.hex_78.Thm_Kyprianou_Ch02_levyBVForcesZeroGaussianV1
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) :
    BV M ↔ ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t => M.X t ω) univ := by
  obtain ⟨hν,hc⟩ := Noba2021.Bridges.actualTripletAdapter M
  let σ : ℝ≥0 := ⟨Real.sqrt (M.σ2 : ℝ),Real.sqrt_nonneg _⟩
  have hσ : σ ^ 2 = M.σ2 := by
    apply Subtype.ext
    change Real.sqrt (M.σ2 : ℝ) ^ 2 = (M.σ2 : ℝ)
    exact Real.sq_sqrt M.σ2.coe_nonneg
  have hchar (t : ℝ≥0) (ξ : ℝ) :
      charFun (P.map (M.X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent ⟨-(-M.γ),σ ^ 2,M.ν,hν⟩ ξ) := by
    rw [neg_neg,hσ]; exact hc t ξ
  have hm := Noba2021.Bridges.smallJumpVariationCriterion M.ν hν
  constructor
  · intro h
    have hz : σ = 0 := by
      by_contra hn
      exact pow_ne_zero 2 hn (hσ.trans h.1)
    exact Kyprianou.Ch02.levyBoundedVariationSufficiencyV1 (-M.γ) σ M.ν hν
      P M.X M.levy hchar ⟨hz,hm.mp h.2⟩
  · intro h
    have hz := Kyprianou.Ch02.levyBVForcesZeroGaussianV1 (-M.γ) σ M.ν hν P M.X M.levy hchar h
    refine ⟨hσ.symm.trans (by simp [hz]),hm.mpr ?_⟩
    exact Kyprianou.Ch02.levyBVForcesFirstJumpMomentV1 (-M.γ) σ M.ν hν P M.X M.levy hchar h

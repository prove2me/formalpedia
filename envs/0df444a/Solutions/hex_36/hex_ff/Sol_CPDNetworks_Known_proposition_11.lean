-- Prove2me | solution 1 for CPDNetworks.Known.proposition_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:18:38.019151+00:00
-- url     : https://prove2.me/submissions/93815c87-fc14-4469-baa3-9acd4d4308ea

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Definitions.hex_e0.hex_3f.Def_CPDNetworks_Known_Setting
import Theorems.hex_89.hex_5b.Thm_CPDNetworks_Unknown_proposition_11

open scoped Matrix
open HighDimProb.RandomMatrices
open MeasureTheory ProbabilityTheory

theorem solution :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ cε : ℝ, 0 < cε ∧
      ∀ (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Fin m → Fin m → Ω → ℝ) (σstar x : ℝ),
        1 ≤ m →
        (∀ i j, Measurable (W i j)) →
        (∀ i j ω, W i j ω = W j i ω) →
        iIndepFun (fun p : {p : Fin m × Fin m // p.1 ≤ p.2} => W p.1.1 p.1.2) P →
        (∀ i j, ∫ ω, W i j ω ∂P = 0) →
        0 < σstar →
        (∀ i j, ∀ᵐ ω ∂P, |W i j ω| ≤ σstar) →
        0 ≤ x →
        (P {ω | 2 * Real.sqrt 2 * (1 + ε) * (⨆ i, Real.sqrt (∑ j, variance (W i j) P)) + x ≤
            matrixOpNorm (Matrix.of fun i j => W i j ω)}).toReal ≤
          m * Real.exp (-x ^ 2 / (cε * σstar ^ 2)) := by
  intro ε hε hε2
  obtain ⟨c, hc, h⟩ := CPDNetworks.Unknown.proposition_11 ε hε hε2
  refine ⟨c, hc, ?_⟩
  intro m Ω _ P _ W σstar x hm hW hsym hind hcen hσ hb hx
  exact h m P W σstar hm hW hsym hind hcen hσ hb x hx

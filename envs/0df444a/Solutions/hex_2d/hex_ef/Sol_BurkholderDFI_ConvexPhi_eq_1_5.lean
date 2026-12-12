-- Prove2me | solution 1 for BurkholderDFI.ConvexPhi.eq_1_5
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-12T17:20:48.839494+00:00
-- url     : https://prove2.me/submissions/8ffa9b0f-c6b5-4561-8c2a-bd0ad178c154

import Mathlib
import Definitions.hex_34.hex_e9.Def_BurkholderDFI_SquareFnLp_Martingale
import Theorems.hex_24.hex_1a.Thm_BurkholderDFI_CondSquare_eq_1_5

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ P ∨ (Submartingale f ℱ P ∧ ∀ n, 1 ≤ n → 0 ≤ᵐ[P] f n))
    (p : ℝ) (hp : 1 ≤ p) (l : ℝ) (hl : 0 < l) :
    ENNReal.ofReal (l ^ p) * P {ω | ENNReal.ofReal l < BurkholderDFI.SquareFnLp.maxFn f ω} ≤
      BurkholderDFI.SquareFnLp.pNorm P p f ^ p := by
  exact BurkholderDFI.CondSquare.eq_1_5 hf p hp l hl

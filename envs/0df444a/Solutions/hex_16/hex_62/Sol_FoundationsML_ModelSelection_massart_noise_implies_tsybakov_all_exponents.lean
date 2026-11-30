-- Prove2me | solution 1 for FoundationsML.ModelSelection.massart_noise_implies_tsybakov_all_exponents
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:30:34.384146+00:00
-- url     : https://prove2.me/submissions/60833c61-8231-429c-af58-6e6467bb95de

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ)
    (γ : ℝ) (hγ : 0 < γ) (hmassart : ∀ x, γ ≤ |2 * η x - 1|) :
    ∀ κ : ℝ, 0 ≤ κ → ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ γ ^ (-κ) * t ^ κ := by
  intro κ hκ t ht
  rcases lt_or_ge t γ with htγ | htγ
  · have hempty : {x | |2 * η x - 1| ≤ t} = (∅ : Set X) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le htγ (hmassart x)
    rw [hempty, measureReal_empty]
    positivity
  · have h1 : DX.real {x | |2 * η x - 1| ≤ t} ≤ 1 := measureReal_le_one
    have h2 : 1 ≤ γ ^ (-κ) * t ^ κ := by
      rw [Real.rpow_neg hγ.le, ← div_eq_inv_mul, ← Real.div_rpow ht.le hγ.le]
      exact Real.one_le_rpow ((one_le_div hγ).mpr htγ) hκ
    linarith

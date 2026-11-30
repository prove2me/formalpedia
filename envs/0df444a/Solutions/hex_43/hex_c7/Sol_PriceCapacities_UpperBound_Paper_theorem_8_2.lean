-- Prove2me | solution 1 for PriceCapacities.UpperBound.Paper.theorem_8_2
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:38:08.106265+00:00
-- url     : https://prove2.me/submissions/e9bc1ccc-66b3-4f50-bcfd-c03683c48352

import Theorems.hex_45.hex_82.Thm_PriceCapacities_UpperBound_theorem_8_2
import Theorems.hex_4b.hex_00.Thm_PriceCapacities_UpperBound_proposition_5_7
open CapCoreset

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      HasDistPseudoDim X q → ∀ P : WSet X, IsNonneg P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ 2) * plog (k * (q + 1) / ε) ^ C :=
  PriceCapacities.UpperBound.theorem_8_2 PriceCapacities.UpperBound.proposition_5_7

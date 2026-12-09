-- Prove2me | solution 1 for Renaud2019.Parisian.negative_initial
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:13.356762+00:00
-- url     : https://prove2.me/submissions/5a9d832d-4587-49cc-bbc2-3085c803792b

import Theorems.hex_f0.hex_6d.Thm_Renaud2019_Parisian_second_scale_identities
import Theorems.hex_f3.hex_8c.Thm_Renaud2019_Parisian_parisian_exit
import Theorems.hex_d1.hex_d2.Thm_Renaud2019_Parisian_proposition1
import Theorems.hex_0e.hex_d3.Thm_Renaud2019_Parisian_Bridges_m4ArbitraryPolicyRecoveryDPP
import Theorems.hex_9a.hex_7e.Thm_Renaud2019_Parisian_Bridges_negativeInitialBarrierOfValue

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    (∀ x < 0, optimalValue L p q x =
      ENNReal.ofReal (Real.exp (phi L (p+q)*x))*optimalValue L p q 0) ∧
    ∀ b ≥ 0, ∀ x < 0, actualBarrierValue L p q b x =
      ENNReal.ofReal (Real.exp (phi L (p+q)*x))*actualBarrierValue L p q b 0 := by
  have hZ := (second_scale_identities L hL p q hp hq W hW).2.2.2.1
  have H (x : ℝ) (hx : x ≤ 0) :
      killedUpValue L p q x 0 = ENNReal.ofReal (Real.exp (phi L (p+q)*x)) := by
    rw [parisian_exit L hL p q hp hq W hW x 0 hx le_rfl,
      hZ x hx,hZ 0 le_rfl,mul_zero,Real.exp_zero,div_one]
  have hZero : killedUpValue L p q 0 0 = 1 := by
    rw [H 0 le_rfl,mul_zero,Real.exp_zero,ENNReal.ofReal_one]
  refine ⟨?_, Bridges.negativeInitialBarrierOfValue L p q W hZ (fun b hb x =>
    (proposition1 L hL p q hp hq W hW b x hb).2)⟩
  intro x hx
  rw [Bridges.m4ArbitraryPolicyRecoveryDPP L hL p q hp hq hZero x hx.le,H x hx.le]

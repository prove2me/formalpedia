-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_infinite_mean_run_optimal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:29:49.463043+00:00
-- url     : https://prove2.me/submissions/d0339c2b-58f7-444d-b6e4-f91a0c1cbd33
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_53.hex_53.Thm_LoeffenRenaud2010_Bridges_actual_zero_ruin_strategy_value
import Theorems.hex_d7.hex_3a.Thm_LoeffenRenaud2010_Bridges_actual_infinite_mean_surviving_terminal_loss
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1) :
    (¬ LoeffenRenaud2010.finiteMean X.ν) → LoeffenRenaud2010.runOptimal X q S K := by

  intro hm x hx
  unfold LoeffenRenaud2010.valueFunction
  rw [if_neg (not_lt_of_ge hx)]
  apply max_eq_left
  apply iSup_le
  intro D
  apply iSup_le
  intro hD
  by_cases hp : 0 < P {w | 0 < ruinTime X x D w}
  · have H := LoeffenRenaud2010.Bridges.actual_infinite_mean_surviving_terminal_loss
      X x q S K hq.le hK hm D hD hp
    simp [LoeffenRenaud2010.strategyValue,not_lt_of_ge hx,H]
  · have hP : P {w | 0 < ruinTime X x D w}=0 := le_bot_iff.mp (le_of_not_gt hp)
    have hR : ∀ᵐ w ∂P, ruinTime X x D w=0 := by
      rw [ae_iff]
      simpa only [pos_iff_ne_zero] using hP
    rw [LoeffenRenaud2010.Bridges.actual_zero_ruin_strategy_value X q x S K hx D hD.1 hR]

-- Prove2me | solution 1 for Mata2024.Bridges.barrierReserveBeforeFirstExit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:15.358947+00:00
-- url     : https://prove2.me/submissions/01402743-259a-4d87-b0d5-e5ea49a8a5fd

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a4.hex_4b.Thm_Mata2024_Bridges_modelStartingGapExitSandwich
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x : ℝ) (hb : 0<b) (hx : x∈Icc 0 b) :
    let T (ω : Ω) : ℝ≥0∞ := min (firstAbove (fun t w => x+M.X t w) b ω)
      (firstBelow (fun t w => x+M.X t w) 0 ω)
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,(t:ℝ≥0∞)<T ω → reserve M x (barrier M b x) t ω=x+M.X t ω := by
  dsimp only
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have H := Mata2024.Bridges.modelStartingGapExitSandwich N b x 0 hb hx.1 le_rfl (by simpa only [add_zero] using hx.2)
  filter_upwards [H] with ω ho
  intro t ht
  change (t:WithTop ℝ≥0) < min (Noba2021.firstAbove (fun t w => x+N.X t w) b ω)
    (Noba2021.firstBelow (fun t w => x+N.X t w) 0 ω) at ht
  exact ((ho t).1 t (by simpa only [add_zero] using ht)).1

-- Prove2me | solution 1 for GlobalTheory.ConvSer.SubstSum.decay_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:13.363804+00:00
-- url     : https://prove2.me/submissions/a5a9ce56-be35-45b8-9b71-6e9ab2056fc9

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.SubstSum
variable {K : Type} [NormedField K] [IsUltrametricDist K] {τ : Type}
omit [IsUltrametricDist K]
namespace GlobalTheory.ConvSer.SubstSum
theorem _root_.solution (θ : ℝ) : Decay θ 0 (1 : MvPowerSeries τ K) := by
  classical
  intro μ
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp
end GlobalTheory.ConvSer.SubstSum

-- Prove2me | solution 1 for GlobalTheory.BddAlg.Le.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:55:36.096206+00:00
-- url     : https://prove2.me/submissions/58f85e0b-3a6a-485d-a669-54f8370cc624

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
namespace GlobalTheory.BddAlg
namespace Le
theorem _root_.solution {c d : ℝ} {S T : MvPowerSeries σ K} (h : Le c S) (h' : Le d T) :
    Le (max c d) (S + T) := fun ν => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h ν) (h' ν))
end Le
end GlobalTheory.BddAlg

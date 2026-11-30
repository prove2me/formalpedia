-- Prove2me | solution 1 for GlobalTheory.ConvSer.nMul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:30:50.204455+00:00
-- url     : https://prove2.me/submissions/fb2065de-5f83-46f1-9ceb-8409a39db855

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
import Theorems.hex_ac.hex_da.Thm_GlobalTheory_ConvSer_nMul_succ
import Theorems.hex_b6.hex_5d.Thm_GlobalTheory_ConvSer_nMul_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer
open MvPowerSeries Finsupp
namespace GlobalTheory.ConvSer
theorem _root_.solution {R : Type*} [CommRing R] (F : FormalGroup R) : nMul F 1 = PowerSeries.X := by
  rw [nMul_succ, nMul_zero]
  exact F.zeroX_eq_X
end GlobalTheory.ConvSer

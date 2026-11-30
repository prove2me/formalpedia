-- Prove2me | solution 1 for GlobalTheory.ConvSer.nMul_hasSubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:56.640848+00:00
-- url     : https://prove2.me/submissions/257f85c4-fbcd-43ab-af59-c4c9bfe4ea2c

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
import Theorems.hex_d2.hex_e1.Thm_GlobalTheory_ConvSer_nMul_constantCoeff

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
theorem _root_.solution {R : Type*} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    PowerSeries.HasSubst (nMul F n) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (nMul_constantCoeff F n)
end GlobalTheory.ConvSer

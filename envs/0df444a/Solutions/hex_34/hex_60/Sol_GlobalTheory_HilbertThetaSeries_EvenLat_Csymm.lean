-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.EvenLat.Csymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T15:27:46.858544+00:00
-- url     : https://prove2.me/submissions/193cb40c-2475-47cf-9d5a-a8b043a8bbad

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_9f.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsEvenPositiveDefiniteIntMatrixDetSq
import Theorems.hex_49.hex_e9.Thm_GlobalTheory_HilbertThetaSeries_EvenLat_Cpos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.EvenLat
namespace GlobalTheory.HilbertThetaSeries.EvenLat
theorem _root_.solution (n : ℕ) : (Cm ℝ n)ᴴ = Cm ℝ n := (Cpos n).1
end GlobalTheory.HilbertThetaSeries.EvenLat

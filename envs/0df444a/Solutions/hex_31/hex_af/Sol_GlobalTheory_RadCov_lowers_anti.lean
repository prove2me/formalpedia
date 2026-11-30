-- Prove2me | solution 1 for GlobalTheory.RadCov.lowers_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:34:41.521449+00:00
-- url     : https://prove2.me/submissions/b7094307-39c9-4f82-9355-a52e63adc3a7

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Theorems.hex_41.hex_17.Thm_GlobalTheory_RadCov_lowers_succ_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RadCov
variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {n : ℕ}
namespace GlobalTheory.RadCov
theorem _root_.solution {F : ℕ → Submodule R (Fin n → K)} (hF : Monotone F) : Antitone (lowers F) :=
  antitone_nat_of_succ_le (lowers_succ_le hF)
end GlobalTheory.RadCov

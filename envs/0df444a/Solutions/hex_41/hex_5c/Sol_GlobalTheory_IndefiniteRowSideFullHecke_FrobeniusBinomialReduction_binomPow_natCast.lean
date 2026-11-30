-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusBinomialReduction.binomPow_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:05:41.742233+00:00
-- url     : https://prove2.me/submissions/3e016d71-fffb-40d7-b7e8-2e7bb24b4a7b

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusBinomialReduction
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusBinomialReduction
theorem _root_.solution (k : Type) [Field k] (l : ℕ) [Fact l.Prime] [CharP k l] (m : ℕ) :
    binomPow k l (m : ℤ_[l]) = (1 + PowerSeries.X) ^ m := by
  rw [binomPow, PowerSeries.binomialSeries_nat]
  simp
end GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusBinomialReduction

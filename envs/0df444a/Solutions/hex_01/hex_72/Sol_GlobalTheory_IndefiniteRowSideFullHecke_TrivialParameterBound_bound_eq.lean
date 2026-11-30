-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound.bound_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:02:36.515173+00:00
-- url     : https://prove2.me/submissions/5b4b94c5-acf1-4e19-a968-c270144f6470

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound
open Formalism.UG GlobalTheory.PRep GlobalTheory.LGrp GlobalTheory.LFun
namespace GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound
theorem _root_.solution (q n : ℕ) : ((q : ℝ) ^ 2) ^ (((n : ℝ) - 1) / 2) = (q : ℝ) ^ ((n : ℝ) - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  push_cast
  ring
end GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound

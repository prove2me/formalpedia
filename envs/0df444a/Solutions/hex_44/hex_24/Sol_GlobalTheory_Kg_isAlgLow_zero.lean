-- Prove2me | solution 1 for GlobalTheory.Kg.isAlgLow_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:09:33.901062+00:00
-- url     : https://prove2.me/submissions/da328021-35b7-4c10-9565-528f81ee91b7

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg
namespace GlobalTheory.Kg
theorem _root_.solution {T : Type} [Fintype T] [DecidableEq T] (n : ℕ) :
    IsAlgLow (T := T) (n := n) (d := 1) (fun _ _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨fun τ a b c d => by simp, fun _ _ _ _ _ _ _ => by simp⟩, fun _ _ _ => by simp, fun _ => 1, ?_, by simp, by simp, ?_⟩
  · intro h
    simpa using congrFun h 0
  · intro S hS _
    refine eq_top_iff.2 fun w _ => ?_
    have : w = w 0 • fun _ => (1 : ℂ) := by
      funext i
      fin_cases i
      simp
    rw [this]
    exact S.smul_mem _ hS
end GlobalTheory.Kg

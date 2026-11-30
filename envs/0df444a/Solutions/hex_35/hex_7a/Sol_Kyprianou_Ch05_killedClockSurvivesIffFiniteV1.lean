-- Prove2me | solution 1 for Kyprianou.Ch05.killedClockSurvivesIffFiniteV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:42:53.254851+00:00
-- url     : https://prove2.me/submissions/b845378c-3f80-4280-ba62-e281ee12ff84

import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- A killed strict passage is finite exactly when the un-killed clock precedes death, with equality of its finite-time representative. -/
theorem solution
    {Omega : Type} (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (x : ℝ) (w : Omega) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) ''
      {t : NNReal | 0 < t ∧ x < Y t w})) :
    (PassageFinite Y death x w ↔ T < (death w : ENNReal)) ∧
      (T < (death w : ENNReal) → passageFiniteTime Y death x w = T.toNNReal) := by
  have hc := strictKilledClockFromUnkilledV1 Y death x w T hT
  by_cases hd : T < (death w : ENNReal)
  · rw [if_pos hd] at hc
    have hf : PassageFinite Y death x w := by
      intro ht
      rw [ht] at hc
      exact (ne_of_lt (hd.trans_le le_top)) hc.symm
    exact ⟨⟨fun _ => hd,fun _ => hf⟩,fun _ => congrArg ENNReal.toNNReal hc⟩
  · rw [if_neg hd] at hc
    exact ⟨⟨fun h => False.elim (h hc),fun h => False.elim (hd h)⟩,
      fun h => False.elim (hd h)⟩

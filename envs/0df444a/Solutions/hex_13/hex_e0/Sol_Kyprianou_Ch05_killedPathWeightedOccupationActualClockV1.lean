-- Prove2me | solution 1 for Kyprianou.Ch05.killedPathWeightedOccupationActualClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:00:41.608518+00:00
-- url     : https://prove2.me/submissions/b0edd1ed-7641-4903-9f84-2e1ef05b0b56

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Theorems.hex_52.hex_62.Thm_Kyprianou_Ch05_monotoneKilledWeightedOccupationShiftV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (w : Omega) (hm : Monotone (fun t => Y t w)) (hz : Y 0 w = 0)
    (x : ℝ) (hx : 0 ≤ x) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) ''
      {t : NNReal | 0 < t ∧ x < Y t w}))
    (g : ℝ → ENNReal) :
    (∫⁻ t in Ici (0 : ℝ), if x < Y t.toNNReal w ∧
        (t.toNNReal : WithTop NNReal) < death w then g t else 0 ∂volume) =
      ∫⁻ r in Ioi (0 : ℝ), if PassageFinite Y death x w ∧
        ((passageFiniteTime Y death x w + r.toNNReal : NNReal) : WithTop NNReal) < death w
        then g ((passageFiniteTime Y death x w : ℝ) + r) else 0 ∂volume  := by
  classical
  have h := monotoneKilledWeightedOccupationShiftV1 (fun t => Y t w)
    hm x hx hz T (death w : ENNReal) hT g
  have hc := strictKilledClockFromUnkilledV1 Y death x w T hT
  by_cases ht : T < (death w : ENNReal)
  · rw [if_pos ht] at h hc
    have hf : PassageFinite Y death x w := by
      unfold PassageFinite
      rw [hc]
      exact ne_top_of_lt ht
    have he : passageFiniteTime Y death x w = T.toNNReal :=
      congrArg ENNReal.toNNReal hc
    refine h.trans ?_
    apply lintegral_congr
    intro r
    simp only [hf, true_and, he]
    rfl
  · rw [if_neg ht] at h hc
    have hf : ¬ PassageFinite Y death x w := by
      intro hn
      exact hn hc
    refine h.trans ?_
    simp [hf]

-- Prove2me | solution 1 for Mata2024.Bridges.reflectedClockRestartEither
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:50.695624+00:00
-- url     : https://prove2.me/submissions/babd248a-6115-45aa-aa49-849f8ac9e9c1

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1f.hex_8f.Thm_Mata2024_Bridges_reflectedWeakClockAtUpper
import Theorems.hex_9b.hex_28.Thm_Mata2024_Bridges_reflectedClockFromDrawdown
import Theorems.hex_0e.hex_5a.Thm_Noba2021_Bridges_upperReflectedExitAtFirstContact
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0 = 0)
    (b x : ℝ) (hb : 0 < b) (hx : x∈Ioc 0 b) (weak : Bool)
    (hRaw : Mata2024.weakBelow (fun t (_ : Unit) => x+X t) 0 () =
      Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()) :
    let U : ℝ≥0∞ := Noba2021.firstAbove (fun t (_ : Unit) => x+X t) b ()
    let D : ℝ≥0∞ := Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()
    let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
    let K : ℝ≥0∞ := if weak then Mata2024.weakBelow Y 0 () else Mata2024.strictBelow Y 0 ()
    (¬ U < D → K=D) ∧
    ∀ s : ℝ≥0, U=(s:ℝ≥0∞) → U<D →
      let Xs (t : ℝ≥0) := X (s+t)-X s
      let Ys (t : ℝ≥0) (_ : Unit) := b-(LevyExtrema.SBA.runSup Xs t-Xs t)
      let T : ℝ≥0∞ := if weak then Mata2024.weakBelow Ys 0 () else Mata2024.strictBelow Ys 0 ()
      K=(s:ℝ≥0∞)+T := by
  cases weak
  · dsimp only [Bool.false_eq_true,if_false]
    let Z (t : ℝ≥0) := max (b-x) (LevyExtrema.SBA.runSup X t)-X t
    have hz : Z 0 < b := by
      unfold Z LevyExtrema.SBA.runSup
      rw [Icc_self,image_singleton,csSup_singleton,h0,sub_zero,max_eq_left (sub_nonneg.mpr hx.2)]
      linarith [hx.1]
    have K := (Mata2024.Bridges.reflectedClockFromDrawdown b Z hz).1
    have H := Noba2021.Bridges.upperReflectedExitAtFirstContact X hX h0 b x hb ⟨hx.1.le,hx.2⟩
    dsimp only at H K
    rw [K]
    refine ⟨H.1,?_⟩
    intro s hs ht
    let V (t : ℝ≥0) := X (s+t)-X s
    let A (t : ℝ≥0) := LevyExtrema.SBA.runSup V t-V t
    have ha : A 0 < b := by
      unfold A LevyExtrema.SBA.runSup
      rw [Icc_self,image_singleton,csSup_singleton,sub_self]
      exact hb
    have K' := (Mata2024.Bridges.reflectedClockFromDrawdown b A ha).1
    rw [K']
    exact H.2 s hs ht
  · exact Mata2024.Bridges.reflectedWeakClockAtUpper X hX h0 b x hb ⟨hx.1.le,hx.2⟩ hRaw

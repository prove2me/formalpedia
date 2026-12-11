-- Prove2me | solution 1 for Mata2024.Bridges.reflectedWeakClockAtUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:14.891555+00:00
-- url     : https://prove2.me/submissions/f6f581cc-a4ce-4a54-abe3-877e90985fdd

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_bb.hex_3f.Thm_Mata2024_Bridges_reflectedPrefixRestartAtUpper
import Theorems.hex_e9.hex_ae.Thm_Mata2024_Bridges_weakBelowShiftAfterDelay
import Theorems.hex_45.hex_55.Thm_Mata2024_Bridges_weakBelowAgreeBeforeCutoff
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0 = 0)
    (b x : ℝ) (hb : 0 < b) (hx : x∈Icc 0 b)
    (hRaw : Mata2024.weakBelow (fun t (_ : Unit) => x+X t) 0 () =
      Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()) :
    let U := Noba2021.firstAbove (fun t (_ : Unit) => x+X t) b ()
    let D := Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()
    let Y (t : ℝ≥0) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
    let W := Mata2024.weakBelow (fun t (_ : Unit) => Y t) 0 ()
    (¬ U < D → W=D) ∧
    ∀ s : ℝ≥0, U=(s:WithTop ℝ≥0) → U<D →
      let Xs (t : ℝ≥0) := X (s+t)-X s
      let Ys (t : ℝ≥0) := b-(LevyExtrema.SBA.runSup Xs t-Xs t)
      (W:ℝ≥0∞)=(s:ℝ≥0∞)+(show ℝ≥0∞ from Mata2024.weakBelow (fun t (_ : Unit) => Ys t) 0 ()) := by
  dsimp only
  let R (t : ℝ≥0) := x+X t
  let U := Noba2021.firstAbove (fun t (_ : Unit) => R t) b ()
  let D := Noba2021.firstBelow (fun t (_ : Unit) => R t) 0 ()
  let Y (t : ℝ≥0) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
  let W := Mata2024.weakBelow (fun t (_ : Unit) => Y t) 0 ()
  obtain ⟨hPre,hAfter⟩ := Mata2024.Bridges.reflectedPrefixRestartAtUpper X hX h0 b x hb hx
  have hh := (Noba2021.Bridges.bandExitClassification R b hb
    (by simpa only [R,h0,add_zero] using hx)
    (fun t => continuousWithinAt_const.add (hX t).1)).2.2.2
  have hRe : Mata2024.weakBelow (fun t (_ : Unit) => R t) 0 () = D := hRaw
  constructor
  · intro hn
    have H : D < U ∨ U=⊤ := by
      rcases hh with ⟨hu,_⟩ | ⟨s,_,hu⟩ | ⟨s,_,hd⟩
      · exact Or.inr hu
      · exact (hn hu).elim
      · exact Or.inl hd
    exact (Mata2024.Bridges.weakBelowAgreeBeforeCutoff R Y U 0
      (fun t ht => (hPre t ht).symm) (by rwa [hRe])).trans hRe
  · intro s hs hUD
    change U=(s:WithTop ℝ≥0) at hs
    change U<D at hUD
    have hz (t : ℝ≥0) (ht : t<s) : 0<Y t := by
      have htU : (t:WithTop ℝ≥0) < U := by rw [hs]; exact WithTop.coe_lt_coe.mpr ht
      change 0< b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
      rw [show b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)=x+X t from hPre t htU]
      apply lt_of_not_ge
      intro h
      have htD : (t:WithTop ℝ≥0) < D := htU.trans hUD
      rw [← hRe] at htD
      exact htD.not_ge (sInf_le ⟨t,h,rfl⟩)
    exact Mata2024.Bridges.weakBelowShiftAfterDelay Y _ s 0 hz (hAfter s hs)

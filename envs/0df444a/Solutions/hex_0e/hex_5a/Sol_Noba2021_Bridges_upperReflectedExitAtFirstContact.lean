-- Prove2me | solution 1 for Noba2021.Bridges.upperReflectedExitAtFirstContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:45:33.013853+00:00
-- url     : https://prove2.me/submissions/e0f970c3-c820-43b7-8575-b2f825700c11

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_eb.hex_41.Thm_Noba2021_Bridges_runningSupRestartAtRecord
import Theorems.hex_db.hex_74.Thm_Noba2021_Bridges_strictPassageShiftAfterDelay
import Theorems.hex_11.hex_61.Thm_Noba2021_Bridges_passageAgreesBeforeCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (h0 : X 0 = 0)
    (a x : ℝ) (ha : 0 < a) (hx : x ∈ Icc 0 a) :
    let U := firstAbove (fun t (_ : Unit) => x+X t) a ()
    let D := firstBelow (fun t (_ : Unit) => x+X t) 0 ()
    let H : ℝ≥0∞ := firstAbove (fun t (_ : Unit) =>
      max (a-x) (LevyExtrema.SBA.runSup X t)-X t) a ()
    (¬ U < D → H = D) ∧
    (∀ s : ℝ≥0, U = (s:WithTop ℝ≥0) → U < D →
      let Y (u : ℝ≥0) := X (s+u)-X s
      let V : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup Y t-Y t) a ()
      H = (s:ℝ≥0∞) + V) := by
  dsimp only
  let W (t : ℝ≥0) (_ : Unit) := x+X t
  let U := firstAbove W a ()
  let D := firstBelow W 0 ()
  let Z (t : ℝ≥0) := max (a-x) (LevyExtrema.SBA.runSup X t)-X t
  have ht (s : ℝ≥0) : BddAbove (X '' Icc 0 s) := by
    obtain ⟨B,hB,h⟩ := Noba2021.Bridges.cadlagCompactBound X hX s
    exact ⟨B,fun _ ⟨t,ht,he⟩ => he ▸ (le_abs_self _).trans (h t ht.2)⟩
  have hn (s : ℝ≥0) : (X '' Icc 0 s).Nonempty :=
    ⟨X 0,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩
  obtain ⟨hPre,hUp,hDown,hClass⟩ := Noba2021.Bridges.bandExitClassification
    (fun t => W t ()) a ha (by simpa only [W,h0,add_zero] using hx)
    (fun t => continuousWithinAt_const.add (hX t).1)
  have hU₀ := (Noba2021.Bridges.strictPassageContact W () a
    (fun t => continuousWithinAt_const.add (hX t).1)).1
  have hBefore (t : ℝ≥0) (hT : (t:WithTop ℝ≥0) < U) : X t ≤ a-x := by
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with h | h
    · subst t
      linarith [hx.2]
    · have hp := hU₀ t h hT
      dsimp [W] at hp
      linarith
  have hZ (t : ℝ≥0) (hT : (t:WithTop ℝ≥0) < U) : Z t = a-W t () := by
    have hh : LevyExtrema.SBA.runSup X t ≤ a-x := by
      apply csSup_le (hn t)
      rintro s ⟨s',hs',rfl⟩
      exact hBefore s' ((WithTop.coe_le_coe.mpr hs'.2).trans_lt hT)
    rw [show Z t = max (a-x) (LevyExtrema.SBA.runSup X t)-X t from rfl,max_eq_left hh]
    dsimp [W]
    ring
  have hD₀ : firstAbove (fun t (_ : Unit) => a-W t ()) a () = D := by
    unfold firstAbove D firstBelow
    congr 1
    ext t
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨s,hs,h,rfl⟩
      exact ⟨s,hs,by linarith,rfl⟩
    · rintro ⟨s,hs,h,rfl⟩
      exact ⟨s,hs,by linarith,rfl⟩
  constructor
  · intro hn'
    have hh : D < U ∨ U = ⊤ := by
      rcases hClass with ⟨ht,_⟩ | ⟨s,hs,ht⟩ | ⟨s,hs,ht⟩
      · exact Or.inr ht
      · exact (hn' ht).elim
      · exact Or.inl ht
    have hh' : firstAbove (fun t (_ : Unit) => a-W t ()) a () < U ∨ U = ⊤ := by rwa [hD₀]
    have H := Noba2021.Bridges.passageAgreesBeforeCutoff
      (fun t => a-W t ()) Z a U (fun t ht => (hZ t ht).symm) hh'
    exact H.trans hD₀
  · intro s hs hUD
    change U = (s:WithTop ℝ≥0) at hs
    change U < D at hUD
    have hXs : a-x ≤ X s := by
      have hh := hUp s hs
      dsimp [W] at hh
      linarith
    have hRec (t : ℝ≥0) (ht : t < s) : X t ≤ X s :=
      (hBefore t (by rw [hs]; exact WithTop.coe_lt_coe.mpr ht)).trans hXs
    let Y (u : ℝ≥0) := X (s+u)-X s
    have hAfter (u : ℝ≥0) : Z (s+u) = LevyExtrema.SBA.runSup Y u - Y u := by
      have hR := Noba2021.Bridges.runningSupRestartAtRecord X s u hRec (ht _)
      have hNS : 0 ≤ LevyExtrema.SBA.runSup Y u := by
        have hNY : BddAbove (Y '' Icc 0 u) := by
          obtain ⟨B,hB⟩ := ht (s+u)
          refine ⟨B-X s,?_⟩
          rintro _ ⟨r,hr,rfl⟩
          exact sub_le_sub_right (hB ⟨s+r,⟨bot_le,add_le_add le_rfl hr.2⟩,rfl⟩) _
        have hh := le_csSup hNY (show Y 0 ∈ Y '' Icc 0 u from ⟨0,⟨bot_le,bot_le⟩,rfl⟩)
        change (0:ℝ) ≤ sSup (Y '' Icc 0 u)
        simpa [Y] using hh
      dsimp only [Z]
      rw [hR,max_eq_right (hXs.trans (by linarith))]
      dsimp [Y]
      ring
    have hPre' (t : ℝ≥0) (htt : t ≤ s) : Z t ≤ a := by
      rcases lt_or_eq_of_le htt with hlt | rfl
      · have htU : (t:WithTop ℝ≥0) < U := by rw [hs]; exact WithTop.coe_lt_coe.mpr hlt
        rw [hZ t htU]
        linarith [(hPre t htU (htU.trans hUD)).1]
      · have hh := hAfter 0
        simp only [add_zero] at hh
        rw [hh]
        have hR₀ : LevyExtrema.SBA.runSup Y 0 = Y 0 := by
          unfold LevyExtrema.SBA.runSup
          rw [Icc_self,image_singleton,csSup_singleton]
        rw [hR₀,sub_self]
        exact ha.le
    exact Noba2021.Bridges.strictPassageShiftAfterDelay Z (fun u => LevyExtrema.SBA.runSup Y u-Y u)
      s a hPre' hAfter

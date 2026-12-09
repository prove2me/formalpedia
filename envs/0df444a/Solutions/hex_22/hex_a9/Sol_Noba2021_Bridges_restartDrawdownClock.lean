-- Prove2me | solution 1 for Noba2021.Bridges.restartDrawdownClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:12:26.219823+00:00
-- url     : https://prove2.me/submissions/c10ef983-7f8a-4b24-a8ee-1abdd72e0bd9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_eb.hex_41.Thm_Noba2021_Bridges_runningSupRestartAtRecord
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_db.hex_74.Thm_Noba2021_Bridges_strictPassageShiftAfterDelay
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Z Y : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ) (ha : 0 ≤ a)
    (hZ : IsCadlag Z) (hBefore : ∀ t ≤ s, Z t = 0)
    (hAfter : ∀ u, Z (s+u) = Y u) :
    let U : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup Z t-Z t) a ()
    let V : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup Y t-Y t) a ()
    U = (s:ℝ≥0∞)+V := by
  dsimp only
  apply Noba2021.Bridges.strictPassageShiftAfterDelay
  · intro t ht
    have H : (Z '' Icc 0 t) = {0} := by
      ext z
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact mem_singleton_iff.mpr (hBefore u (hu.2.trans ht))
      · intro hz
        exact ⟨t,⟨bot_le,le_rfl⟩,(hBefore t ht).trans (mem_singleton_iff.mp hz).symm⟩
    change sSup (Z '' Icc 0 t)-Z t ≤ a
    rw [H,csSup_singleton,hBefore t ht,sub_self]
    exact ha
  · intro u
    have hRec (t : ℝ≥0) (ht : t < s) : Z t ≤ Z s := by
      rw [hBefore t ht.le,hBefore s le_rfl]
    obtain ⟨B,hB,h⟩ := Noba2021.Bridges.cadlagCompactBound Z hZ (s+u)
    have hBd : BddAbove (Z '' Icc 0 (s+u)) :=
      ⟨B,fun _ ⟨v,hv,e⟩ => e ▸ (le_abs_self _).trans (h v hv.2)⟩
    have H := Noba2021.Bridges.runningSupRestartAtRecord Z s u hRec hBd
    have he : (fun t => Z (s+t)-Z s) = Y := by
      funext t
      rw [hAfter t,hBefore s le_rfl,sub_zero]
    rw [H,he,hBefore s le_rfl,zero_add,hAfter u]

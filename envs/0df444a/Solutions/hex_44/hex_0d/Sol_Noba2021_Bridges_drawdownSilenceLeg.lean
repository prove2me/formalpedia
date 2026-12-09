-- Prove2me | solution 1 for Noba2021.Bridges.drawdownSilenceLeg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:47:37.601774+00:00
-- url     : https://prove2.me/submissions/30d2eedd-d8f2-469e-b863-5d97b2677215

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_91.hex_2d.Thm_Noba2021_Bridges_shiftedRealRunningSup
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_19.hex_41.Thm_Noba2021_Bridges_strictCrossingAnchorFacts
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s T : ℝ) (ha : 0 < a) :
    let τ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    let y (t : ℝ) := a+p (t-s).toNNReal
    ((T-s).toNNReal:WithTop ℝ≥0) < τ →
      ∀ t ≤ T, 0 ≤ y t - max 0 (rsup (fun z => y z-a) t) := by
  dsimp only
  let S := LevyExtrema.SBA.runSup p
  let f (t : ℝ≥0) := S t-p t
  let τ := firstAbove (fun t (_ : Unit) => f t) a ()
  let y (t : ℝ) := a+p (t-s).toNNReal
  have H := Noba2021.Bridges.runningSupForCadlag p hp h0
  have hC (t : ℝ≥0) : ContinuousWithinAt f (Ici t) t := (H.2.2 t).sub (hp t).1
  have Hτ := Noba2021.Bridges.strictCrossingAnchorFacts f a hC
  have hS0 : S 0=0 := by
    change sSup (p '' Icc (0:ℝ≥0) 0)=0
    rw [Icc_self,image_singleton,csSup_singleton,h0]
  have hrun (t : ℝ) : rsup (fun z => y z-a) t = S (t-s).toNNReal := by
    have he : (fun z => y z-a) = fun z : ℝ => p (z-s).toNNReal := by
      funext z; unfold y; ring
    rw [he]
    exact (Noba2021.Bridges.shiftedRealRunningSup p s t).2
  intro hτ t ht
  change 0 ≤ y t - max 0 (rsup (fun z => y z-a) t)
  rw [hrun,max_eq_right (H.2.1 _).2]
  let u := (t-s).toNNReal
  have Hu : (u:WithTop ℝ≥0) < τ := (WithTop.coe_le_coe.mpr
    (Real.toNNReal_mono (sub_le_sub_right ht s))).trans_lt hτ
  have hf : f u ≤ a := by
    rcases eq_or_lt_of_le (zero_le (a:=u)) with h|h
    · rw [← h]
      change S 0-p 0 ≤ a
      rw [hS0,h0,sub_self]; exact ha.le
    · exact Hτ.1 u h Hu
  change S u-p u ≤ a at hf
  change 0 ≤ a+p u-S u
  linarith

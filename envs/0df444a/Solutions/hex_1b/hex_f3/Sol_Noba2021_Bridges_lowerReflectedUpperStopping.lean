-- Prove2me | solution 1 for Noba2021.Bridges.lowerReflectedUpperStopping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:12:34.947265+00:00
-- url     : https://prove2.me/submissions/eff488fb-7cf0-4d33-ae20-317b7d3dba2a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_01.hex_03.Thm_Noba2021_Bridges_adaptedRunningSupFromCadlag
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_1f.hex_02.Thm_Noba2021_Bridges_stoppingTimeCongrCompleted
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x : ℝ) : IsStoppingTime F (firstAbove (lower M x) a) := by
  obtain ⟨Z,hA,h0,hC,hE⟩ := Noba2021.Bridges.adaptedCadlagModification M
  let V (t : ℝ≥0) (ω : Ω) := -Z t ω
  let Y (t : ℝ≥0) (ω : Ω) := max x (LevyExtrema.SBA.runSup (fun u => V u ω) t)-V t ω
  have hVC (ω : Ω) : IsCadlag (fun t => V t ω) := by
    intro t
    obtain ⟨v,hv⟩ := (hC ω t).2
    exact ⟨(hC ω t).1.neg,⟨-v,hv.neg⟩⟩
  have hV0 (ω : Ω) : V 0 ω = 0 := by simp [V,h0]
  have hA' : Adapted F V := fun t => (hA t).neg
  have hs := Noba2021.Bridges.adaptedRunningSupFromCadlag F V hA' hVC hV0
  have hy : Adapted F Y := fun t => (measurable_const.max (hs t)).sub (hA' t)
  have hc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t := by
    refine Eventually.of_forall (fun ω t => ?_)
    exact (continuousWithinAt_const.max ((Noba2021.Bridges.runningSupForCadlag
      (fun u => V u ω) (hVC ω) (hV0 ω)).2.2 t)).sub ((hVC ω t).1)
  have hτ := Noba2021.Bridges.adaptedStrictPassageStopping M Y a hy hc
  refine Noba2021.Bridges.stoppingTimeCongrCompleted M _ _ hτ ?_
  filter_upwards [hE] with ω ho
  have he (t : ℝ≥0) : Y t ω = lower M x t ω := by
    unfold Y lower Kyprianou.Ch03.reflectedInf V
    simp only [ho,sub_neg_eq_add]
  unfold firstAbove
  congr 1
  ext u
  simp only [mem_setOf_eq,he]

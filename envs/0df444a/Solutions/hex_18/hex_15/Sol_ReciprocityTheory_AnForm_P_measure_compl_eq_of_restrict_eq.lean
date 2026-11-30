-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.measure_compl_eq_of_restrict_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:21.647132+00:00
-- url     : https://prove2.me/submissions/6e094595-3091-4c29-ad26-fd19cff5cc23

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_88.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundB
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (V : Set X) (hV : IsOpen V)
    (h1 : μ.restrict V = ν.restrict V) (h2 : μ Set.univ = ν Set.univ) : μ Vᶜ = ν Vᶜ := by
  have hm : MeasurableSet V := hV.measurableSet
  have hVV : μ V = ν V := by
    have := congrArg (fun m : Measure X => m Set.univ) h1
    simpa [Measure.restrict_apply MeasurableSet.univ] using this
  rw [measure_compl hm (measure_ne_top μ V), measure_compl hm (measure_ne_top ν V), hVV, h2]
end ReciprocityTheory.AnForm.P

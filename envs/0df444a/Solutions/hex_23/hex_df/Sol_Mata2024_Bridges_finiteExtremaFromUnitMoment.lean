-- Prove2me | solution 1 for Mata2024.Bridges.finiteExtremaFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:02:43.552407+00:00
-- url     : https://prove2.me/submissions/196ed84a-0e7e-474c-9520-940d3a926cff

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f8.hex_61.Thm_Kyprianou_Ch07_finiteMeanMaximalUnitOscillationsIntegrable
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Theorems.hex_84.hex_00.Thm_Noba2021_Bridges_compactPathSupUnitBound
import Theorems.hex_e7.hex_5f.Thm_Noba2021_Bridges_measurableCompactPathSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Integrable (M.X 1) P) :
    ∀ T : ℝ≥0, Integrable (fun ω => LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T) P := by
  intro T
  have hX := Noba2021.Bridges.realLevyLawAdapter M
  have hosc := Kyprianou.Ch07.finiteMeanMaximalUnitOscillationsIntegrable P M.X hX hM.abs
  have hbound := Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag P M.X hX
  obtain ⟨n,hn⟩ := exists_nat_ge T
  have hn' : T ≤ (n + 1 : ℝ≥0) := hn.trans (le_add_of_nonneg_right (by positivity))
  let A (j : ℕ) (ω : Ω) := Kyprianou.Ch07.maximalUnitIncrement M.X j ω
  let V (ω : Ω) := LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T
  have hp : ∀ᵐ ω ∂P, BddAbove ((fun t => |M.X t ω|) '' Icc 0 T) ∧
      0 ≤ V ω ∧ V ω ≤ ∑ j ∈ Finset.range (n+1), A j ω := by
    filter_upwards [hbound] with ω hω
    exact Noba2021.Bridges.compactPathSupUnitBound (fun t => M.X t ω) (fun j => A j ω)
      (congrFun M.levy.start_zero ω) hω n T hn'
  have hm := Noba2021.Bridges.measurableCompactPathSup P M.X T hX.1
    (M.levy.cadlag_ae.mono (fun _ hw t => (hw t).1)) (hp.mono fun _ hw => hw.1)
  have hi : Integrable (fun ω => ∑ j ∈ Finset.range (n+1), A j ω) P :=
    integrable_finset_sum _ (fun j _ => hosc j)
  refine hi.mono' hm ?_
  filter_upwards [hp] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg hω.2.1]
  exact hω.2.2

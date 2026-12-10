-- Prove2me | solution 1 for Mata2024.Bridges.cadlagLeftLimitsMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:52:27.175207+00:00
-- url     : https://prove2.me/submissions/0c84a73b-469f-42c3-be85-7b8eb0b73d18

import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) :
    Measurable X ∧ Measurable (leftLim X) := by
  classical
  obtain ⟨G,hmG,hG⟩ := Mata2024.Bridges.rawPathEvaluation
  have hmX : Measurable X := by
    have H := hmG.comp (measurable_id.prodMk (show Measurable (fun _ : ℝ≥0 => X) from measurable_const))
    change Measurable (fun t => G (t,X)) at H
    simpa only [hG X (fun t => (hX t).1)] using H
  refine ⟨hmX,?_⟩
  let d (n : ℕ) : ℝ≥0 := 1/((n:ℝ≥0)+1)
  let Y (n : ℕ) (u : ℝ≥0) := X (u-d n)
  have hy (n : ℕ) : Measurable (Y n) := hmX.comp (measurable_id.sub_const _)
  let L (u : ℝ≥0) := limUnder atTop (fun n => Y n u)
  have hmL : Measurable L :=
    (StronglyMeasurable.limUnder (l:=atTop) (fun n => (hy n).stronglyMeasurable)).measurable
  have hD : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (u : ℝ≥0) (hu : 0<u) : L u = leftLim X u := by
    have ht : Tendsto (fun n => u-d n) atTop (𝓝[<] u) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => ?_)⟩
      · simpa only [tsub_zero] using tendsto_const_nhds.sub hD
      · exact tsub_lt_self hu (by dsimp [d]; positivity)
    obtain ⟨l,hl⟩ := (hX u).2
    haveI : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hu⟩
    rw [leftLim_eq_of_tendsto hl]
    exact (hl.comp ht).limUnder_eq
  have H : Measurable (fun u : ℝ≥0 => if u ∈ ({0}:Set ℝ≥0) then leftLim X 0 else L u) :=
    Measurable.ite (measurableSet_singleton (0:ℝ≥0))
    (measurable_const : Measurable (fun _ : ℝ≥0 => leftLim X 0)) hmL
  convert H using 1
  funext u
  by_cases hu : u=0
  · simp [hu]
  · have hpos : 0<u := pos_iff_ne_zero.mpr hu
    simp [hu,he u hpos]

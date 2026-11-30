-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.defectiveFreshPathTransition
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:40.50459+00:00
-- url     : https://prove2.me/submissions/5b07bf4a-c07d-4caa-95cb-979de12563bf

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open Kyprianou.Ch05

theorem solution
    {E : Type} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (η F : Measure ℝ) [SFinite η] [IsProbabilityMeasure F]
    (r : ENNReal) (_hr : r ≠ ⊤)
    (C : Set E) (j : E → ℝ) (R : E → E)
    (hj : Measurable j) (hR : Measurable R)
    (hFresh : (μ.restrict C).map (fun z => (j z,R z)) = (r • F).prod μ) :
    ((η.prod μ).restrict (univ ×ˢ C)).map
      (fun p => (p.1+j p.2, R p.2)) =
      (η.conv (r • F)).prod μ := by
  let : SFinite (r • F) := by infer_instance
  let A : (ℝ × ℝ) × E → ℝ × E := Prod.map (fun p => p.1+p.2) id
  let B : ℝ × (ℝ × E) → ℝ × E := fun p => (p.1+p.2.1,p.2.2)
  have hA : Measurable A := by fun_prop
  have hB : Measurable B := by fun_prop
  have hJ : Measurable (Prod.map (id : ℝ → ℝ) (fun z => (j z,R z))) := by
    exact measurable_id.prodMap (hj.prodMk hR)
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  change (η.prod (μ.restrict C)).map (B ∘ Prod.map id (fun z => (j z,R z))) = _
  rw [← Measure.map_map hB hJ, ← Measure.map_prod_map _ _ measurable_id (hj.prodMk hR),
    Measure.map_id, hFresh]
  rw [← Measure.prodAssoc_prod, Measure.map_map hB MeasurableEquiv.prodAssoc.measurable]
  change (((η.prod (r • F)).prod μ).map A) = _
  dsimp only [A]
  have hm : Measurable (fun p : ℝ × ℝ => p.1+p.2) := measurable_fst.add measurable_snd
  rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  rfl

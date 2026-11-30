-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.normalizedPushforwardApply
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:59:23.066073+00:00
-- url     : https://prove2.me/submissions/209babab-f0ac-49f6-b44e-9fab6c136d18

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.ENNReal.Real
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- Evaluation of a normalised restricted pushforward on any measurable target set. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (f : Ω → ℝ) (S : Set ℝ)
    (hE : NullMeasurableSet E P) (hf : AEMeasurable f (P.restrict E))
    (hS : MeasurableSet S) :
    (((P E)⁻¹ • Measure.map f (P.restrict E)) S).toReal =
      (P {w | w ∈ E ∧ f w ∈ S}).toReal / (P E).toReal := by
  have hset : f ⁻¹' S ∩ E = {w | w ∈ E ∧ f w ∈ S} := by
    ext w
    exact and_comm
  rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable hf hS,
    Measure.restrict_apply₀' hE, hset, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

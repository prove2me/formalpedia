-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.prmFiniteNaturalCountLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:54:51.504586+00:00
-- url     : https://prove2.me/submissions/38f4017e-6885-4f5b-a419-1cbe12a87df9


import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- For each finite-intensity measurable set, the natural-valued floor of the Chapter 2 count is measurable and has the correct Poisson law. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E)
    (R : Ω → Measure E)
    (h : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m R)
    (A : Set E) (hA : MeasurableSet A) (hfin : m A < ⊤) :
    Measurable (fun w => Nat.floor (R w A).toReal) ∧
      P.map (fun w => Nat.floor (R w A).toReal) = poissonMeasure (m A).toNNReal := by
  let g : ENNReal → Nat := fun z => Nat.floor z.toReal
  have hg : Measurable g := Nat.measurable_floor.comp ENNReal.measurable_toReal
  refine ⟨hg.comp (h.1.1 A hA),?_⟩
  change P.map (g ∘ fun w => R w A) = _
  rw [← Measure.map_map hg (h.1.1 A hA), h.1.2.2.1 A hA hfin]
  rw [Measure.map_map hg (by fun_prop)]
  have hid : g ∘ (Nat.cast : Nat → ENNReal) = id := by
    funext k
    simp [g]
  rw [hid,Measure.map_id]

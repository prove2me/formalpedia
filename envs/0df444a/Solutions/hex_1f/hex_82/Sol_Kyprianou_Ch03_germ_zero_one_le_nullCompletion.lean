-- Prove2me | solution 1 for Kyprianou.Ch03.germ_zero_one_le_nullCompletion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:03:40.433657+00:00
-- url     : https://prove2.me/submissions/de9d148f-376a-462f-8083-def81549cbf9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e2.hex_59.Def_DurrettProbability_Brownian
import Theorems.hex_63.hex_3a.Thm_Kyprianou_Ch03_germ_events_are_nullMeasurable

open MeasureTheory ProbabilityTheory DurrettProbability Set
open scoped NNReal

set_option autoImplicit false

/-!
Null-pack wormhole (math.PR ← measure completion):
0–1 + null-measurability ⇒ every germ event is generateFrom-null-pack measurable.
Open leaf: `germ_events_are_nullMeasurable`.
-/

open Kyprianou.Ch03 in
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (h01 : ∀ {A : Set Omega}, @MeasurableSet Omega (germSigma Y) A → P A = 0 ∨ P A = 1) :
    germSigma Y ≤
      MeasurableSpace.generateFrom
        {A : Set Omega | ∃ N : Set Omega, MeasurableSet N ∧ P N = 0 ∧ A ⊆ N} := by
  intro A hA
  have hNM : NullMeasurableSet A P := germ_events_are_nullMeasurable P Y hA
  set Npack : Set (Set Omega) :=
    {B : Set Omega | ∃ N : Set Omega, MeasurableSet N ∧ P N = 0 ∧ B ⊆ N}
  rcases h01 hA with h0 | h1
  · obtain ⟨N, hAN, hNmeas, hN0⟩ := exists_measurable_superset_of_null h0
    exact MeasurableSpace.measurableSet_generateFrom ⟨N, hNmeas, hN0, hAN⟩
  · have hAc0 : P Aᶜ = 0 := (prob_compl_eq_zero_iff₀ hNM).2 h1
    obtain ⟨N, hAN, hNmeas, hN0⟩ := exists_measurable_superset_of_null hAc0
    have hAc_gen : MeasurableSet[MeasurableSpace.generateFrom Npack] Aᶜ :=
      MeasurableSpace.measurableSet_generateFrom ⟨N, hNmeas, hN0, hAN⟩
    simpa [compl_compl] using hAc_gen.compl

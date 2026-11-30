-- Prove2me | solution 1 for Kyprianou.Ch05.levyCountableHitRegularZeroOneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:48:07.44951+00:00
-- url     : https://prove2.me/submissions/dd3fc325-b930-44e2-84e9-2525df1d8ffc

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_f8.hex_df.Thm_Kyprianou_Ch05_levyDiscountedHitPathRepresentationV1
import Theorems.hex_e8.hex_23.Thm_Kyprianou_Ch05_discountedHitPayoffInfV1
import Theorems.hex_1a.hex_b3.Thm_Kyprianou_Ch05_levyCountableHitClockV1
import Theorems.hex_57.hex_33.Thm_Kyprianou_Ch05_discountSupOneIffInfZeroV1
import Theorems.hex_a7.hex_20.Thm_Kyprianou_Ch05_levyZeroOnePathEventV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Countable-set regularity is a time-zero event with a measurable path
representative, hence has probability zero or one. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ)
    :
    let B := {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) = 0}
    P B = 0 ∨ P B = 1 := by
  have hStop := Kyprianou.Ch05.levyCountableHitClockV1 P F X hX hF y
  have hDisc := Kyprianou.Ch05.discountSupOneIffInfZeroV1
  have hZeroOne := Kyprianou.Ch05.levyZeroOnePathEventV1 P F X hX hF
  obtain ⟨g, hg, he⟩ := Kyprianou.Ch05.levyDiscountedHitPathRepresentationV1 P X hX F hF
  let B := {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) = 0}
  let C : Set (ℝ≥0 → ℝ) := {f | (⨆ n : ℕ, g (y n, f)) = 1}
  have hb : MeasurableSet[F 0] B := by
    have h := hStop 0
    have he : B = {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) ≤
        (0 : WithTop ℝ≥0)} := by
      ext w
      exact ⟨fun hw => le_of_eq hw, fun hw => le_antisymm hw bot_le⟩
    rw [he]
    exact h
  have hc : MeasurableSet C :=
    (Measurable.iSup (fun n => hg.comp (measurable_prodMk_left (x := y n))))
      (measurableSet_singleton 1)
  apply hZeroOne B hb C hc
  filter_upwards [ae_all_iff.2 (fun n : ℕ => he (y n))] with w hw
  change (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) = 0 ↔
    (⨆ n : ℕ, g (y n, fun t => X t w)) = 1
  have h (n : ℕ) : g (y n, fun t => X t w) =
      if Kyprianou.Ch03.firstHittingTime X {y n} w = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-(ENNReal.toReal (Kyprianou.Ch03.firstHittingTime X {y n} w)))) := by
    rw [hw n, Kyprianou.Ch05.discountedHitPayoffInfV1 (fun t => X t w) (y n)]
    rfl
  simp only [h]
  exact (hDisc (fun n => Kyprianou.Ch03.firstHittingTime X {y n} w)).symm

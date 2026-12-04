-- Prove2me | solution 1 for completedNaturalFuturePathLawOnPastEventV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:51:37.438394+00:00
-- url     : https://prove2.me/submissions/e5e1bc1f-733e-4310-8471-87db96bae2e9

import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_a0.hex_3c.Thm_Kyprianou_Ch05_genericPiPathMeasureEqV1
import Theorems.hex_7a.hex_f0.Thm_Kyprianou_Ch07_Bridges_stationaryWholeShiftedPathLaw
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (s : NNReal) (D : Set Ω) (hD : MeasurableSet[F s] D) :
    (P.restrict D).map (fun w t => X (s+t) w - X s w) =
      P D • P.map (fun w t => X (s+t) w - X s w) := by
  rw [Kyprianou.Ch07.Bridges.stationaryWholeShiftedPathLaw P X hX s]
  let U (w : Ω) := fun t : NNReal => X (s+t) w - X s w
  let W (w : Ω) := fun t : NNReal => X t w
  have hmU : Measurable U := measurable_pi_lambda _ (fun t => (hX.1 (s+t)).sub (hX.1 s))
  have hmW : Measurable W := measurable_pi_lambda _ hX.1
  have hDm : MeasurableSet D := F.le s D hD
  apply Kyprianou.Ch05.genericPiPathMeasureEqV1
  · rw [Measure.map_apply hmU MeasurableSet.univ, preimage_univ]
    exact measure_ne_top _ _
  · intro J B hB
    let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
    let ts : Fin (Fintype.card J) → NNReal := fun i => (e.symm i).val
    let As : Fin (Fintype.card J) → Set ℝ := fun i => B (ts i)
    have hAs (i) : MeasurableSet (As i) := hB (ts i) (e.symm i).property
    have hπ : MeasurableSet (Set.pi (J : Set NNReal) B) :=
      MeasurableSet.pi J.countable_toSet hB
    have hSwitch (f : NNReal → ℝ) :
        f ∈ Set.pi (J : Set NNReal) B ↔ ∀ i, f (ts i) ∈ As i := by
      constructor
      · intro h i
        exact h (ts i) (e.symm i).property
      · intro h t ht
        simpa only [ts, As, e.symm_apply_apply] using h (e ⟨t,ht⟩)
    have heU : U ⁻¹' Set.pi (J : Set NNReal) B ∩ D =
      {w | w ∈ D ∧ ∀ i, X (s+ts i) w - X s w ∈ As i} := by
      ext w
      exact (and_comm.trans ((and_congr_right (fun _ => hSwitch (U w)))))
    have heW : W ⁻¹' Set.pi (J : Set NNReal) B =
        {w | ∀ i, X (ts i) w ∈ As i} := Set.ext fun w => hSwitch (W w)
    rw [Measure.map_apply hmU hπ, Measure.restrict_apply' hDm, Measure.smul_apply,
      smul_eq_mul, Measure.map_apply hmW hπ, heU, heW]
    exact completedNaturalFiltrationFutureRectanglesV1 P F X hX hF s _ ts As D hAs hD


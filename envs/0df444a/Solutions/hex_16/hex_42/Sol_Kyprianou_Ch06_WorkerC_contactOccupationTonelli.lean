-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.contactOccupationTonelli
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:19:40.758365+00:00
-- url     : https://prove2.me/submissions/e0228073-d48d-4d9b-811a-d58206640e41

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (C : Set (NNReal × Omega)) (hC : MeasurableSet C)
    (T : NNReal) :
    let V := Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))
    let U := V.restrict (Set.Icc 0 T)
    0 < P {w | 0 < (∫ s, if (s,w) ∈ C then (1 : Real) else 0 ∂U)} ↔
      0 < (∫⁻ s, P {w | (s,w) ∈ C} ∂U) := by
  classical
  dsimp only
  let V := Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))
  let U := V.restrict (Set.Icc 0 T)
  change 0 < P {w | 0 < (∫ s, if (s,w) ∈ C then (1 : Real) else 0 ∂U)} ↔
    0 < (∫⁻ s, P {w | (s,w) ∈ C} ∂U)
  have hfin : U univ < ⊤ := by
    dsimp [U,V]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.map_apply (by fun_prop) measurableSet_Icc]
    rw [Measure.restrict_apply (measurableSet_Icc.preimage (by fun_prop))]
    apply lt_of_le_of_lt (measure_mono (t := Icc (0 : Real) (T : Real)) ?_) (by simp)
    intro x hx
    refine ⟨hx.2, ?_⟩
    have h := hx.1.2
    exact_mod_cast (Real.toNNReal_le_iff_le_coe.mp h)
  letI : IsFiniteMeasure U := ⟨hfin⟩
  let A (w : Omega) : Set NNReal := {s | (s,w) ∈ C}
  have hA (w : Omega) : MeasurableSet (A w) :=
    hC.preimage (measurable_id.prodMk measurable_const)
  have hI (w : Omega) :
      (∫ s, if (s,w) ∈ C then (1 : Real) else 0 ∂U) = (U (A w)).toReal := by
    change (∫ s, (A w).indicator (fun _ => (1 : Real)) s ∂U) = _
    rw [integral_indicator (hA w), integral_const]
    simp [Measure.real, Measure.restrict_apply, hA w]
  have he : {w | 0 < (∫ s, if (s,w) ∈ C then (1 : Real) else 0 ∂U)} =
      {w | 0 < U (A w)} := by
    ext w
    simp only [Set.mem_setOf_eq, hI]
    exact ENNReal.toReal_pos_iff.trans (and_iff_left (measure_lt_top U _))
  rw [he]
  have hm : Measurable (fun w => U (A w)) := by
    first | exact measurable_measure_prodMk_right (μ := U) hC | exact measurable_measure_prodMk_right (ν := U) hC | exact measurable_measure_prodMk_right hC
  have hflip : (∫⁻ w, U (A w) ∂P) = ∫⁻ s, P {w | (s,w) ∈ C} ∂U := by
    calc
      (∫⁻ w, U (A w) ∂P) = (U.prod P) C :=
        (Measure.prod_apply_symm (μ := U) (ν := P) hC).symm
      _ = ∫⁻ s, P {w | (s,w) ∈ C} ∂U :=
        Measure.prod_apply (μ := U) (ν := P) hC
  rw [← hflip, lintegral_pos_iff_support hm]
  have hsupport : {w | 0 < U (A w)} = Function.support (fun w => U (A w)) := by
    ext w
    simp [Function.mem_support, pos_iff_ne_zero]
  rw [hsupport]

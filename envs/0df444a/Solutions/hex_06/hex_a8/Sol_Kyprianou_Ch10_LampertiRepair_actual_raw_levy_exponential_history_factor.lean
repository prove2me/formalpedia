-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_raw_levy_exponential_history_factor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:50:51.357369+00:00
-- url     : https://prove2.me/submissions/028dfb46-2035-4ff4-9042-9989515551d1

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x : ℝ) (s d q : Time) (A : Set Ω)
    (hA : MeasurableSet[MeasurableSpace.comap
       (fun w (r : {a : Time // a ≤ s}) => X.path r.1 w) inferInstance] A) :
    let E (a : ℝ) := ENNReal.ofReal (Real.exp (-((q : ℝ)*a)))
    (∫⁻ w in A, E (X.path (s+d) w) ∂X.law x) =
      (∫⁻ w in A, E (X.path s w) ∂X.law x) *
        (∫⁻ w, E (X.path d w) ∂X.law 0) := by
  let E (a : ℝ) := ENNReal.ofReal (Real.exp (-((q : ℝ)*a)))
  let P := X.law x
  let F := fun w (r : {a : Time // a ≤ s}) => X.path r.1 w
  let N := MeasurableSpace.comap F inferInstance
  letI : MeasurableSpace Ω := m
  let B := fun w => X.path (s+d) w - X.path s w
  let A' := A.indicator (fun w => E (X.path s w))
  let J := E ∘ B
  letI : MeasurableSpace Ω := m
  have hE : Measurable E := by unfold E; fun_prop
  have hF : Measurable F := measurable_pi_lambda _ fun r => X.coordinate_measurable r.1
  have hN : N ≤ m := measurable_iff_comap_le.1 hF
  have hAm : MeasurableSet A := hN _ hA
  have hs : Measurable[N] (X.path s) :=
    Measurable.of_comap_le (MeasurableSpace.comap_le_comap_pi
      (g := fun r : {a : Time // a ≤ s} => X.path r.1) ⟨s,le_rfl⟩)
  have hAprime : Measurable[N] A' := (hE.comp hs).indicator hA
  have hB : Measurable B := (X.coordinate_measurable (s+d)).sub (X.coordinate_measurable s)
  have hJ : Measurable J := hE.comp hB
  have hJc : Measurable[MeasurableSpace.comap B inferInstance] J :=
    hE.comp (Measurable.of_comap_le le_rfl)
  have hI : IndepFun A' J P := indep_of_indep_of_le (hX.2.2 x s d)
    (measurable_iff_comap_le.1 hAprime) (measurable_iff_comap_le.1 hJc)
  have hL : (∫⁻ w, J w ∂P) = ∫⁻ w, E (X.path d w) ∂X.law 0 := by
    change (∫⁻ w, E (B w) ∂P) = _
    rw [← lintegral_map hE hB,show P.map B = _ from hX.2.1 x s d,
      lintegral_map hE (X.coordinate_measurable d)]
  have hAint : (∫⁻ w, A' w ∂P) = ∫⁻ w in A, E (X.path s w) ∂P := lintegral_indicator hAm _
  have hStep := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hAprime.mono hN le_rfl) hJ hI
  rw [hAint,hL] at hStep
  change (∫⁻ w in A, E (X.path (s+d) w) ∂P) = _
  rw [← lintegral_indicator hAm]
  refine Eq.trans ?_ hStep
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ A
  · simp only [A',J,Pi.mul_apply,Function.comp_apply,indicator_of_mem hw]
    unfold E B
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  · simp [A',hw]

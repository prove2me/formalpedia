-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.levy_driver_and_independent_killing_lift_through_coupling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:20:17.936518+00:00
-- url     : https://prove2.me/submissions/af6451d9-997f-4a24-a71f-f3723cda295b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open ProbabilityTheory MeasureTheory
open Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem indep_fun_of_marginal_pullback
    {Ω D S V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace S] [MeasurableSpace V]
    (P : Measure Ω) (R : Measure D) [IsFiniteMeasure P] [IsFiniteMeasure R] (p : Ω → D)
    (hp : Measurable p) (hR : P.map p = R)
    (f : D → S) (g : D → V) (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g R) : IndepFun (f ∘ p) (g ∘ p) P := by
  have H := h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  apply (indepFun_iff_map_prod_eq_prod_map_map (hf.comp hp).aemeasurable (hg.comp hp).aemeasurable).2
  have Ef : P.map (f ∘ p) = R.map f := by rw [← hR,Measure.map_map hf hp]
  have Eg : P.map (g ∘ p) = R.map g := by rw [← hR,Measure.map_map hg hp]
  have Efg : P.map ((fun d => (f d,g d)) ∘ p) = R.map (fun d => (f d,g d)) := by
    rw [← hR,Measure.map_map (hf.prodMk hg) hp]
  change P.map ((fun d => (f d,g d)) ∘ p) = (P.map (f ∘ p)).prod (P.map (g ∘ p))
  rw [Efg,Ef,Eg]
  exact H

theorem solution
    {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths D) (ζ : D → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hI : IndependentKilling X ζ) (hE : HasKilledLaplaceExponent X ζ T)
    (hK : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing)
    (Q : ℝ → Measure Ω) (hQ : ∀ x, IsProbabilityMeasure (Q x))
    (p : Ω → D) (hp : Measurable p) (hP : ∀ x, (Q x).map p = X.law x) :
    ∃ Z : Levy.PositiveJumpPaths Ω,
      (∀ x, Z.law x = Q x) ∧ (∀ t w, Z.path t w = X.path t (p w)) ∧
      Levy.HasLevyLaw Z ∧ IndependentKilling Z (ζ ∘ p) ∧
      HasKilledLaplaceExponent Z (ζ ∘ p) T ∧
      (∀ x : Time, 0 < x → Killing.HasExponentialKilling (Z.law (x : ℝ)) (ζ ∘ p) T.killing) := by
  have hMap (x : ℝ) {S : Type} [MeasurableSpace S] (f : D → S) (hf : Measurable f) :
      (Q x).map (f ∘ p) = (X.law x).map f := by rw [← hP x,Measure.map_map hf hp]
  have hInit (x : ℝ) : Q x {w | X.path 0 (p w) = x} = 1 := by
    calc
      _ = ((Q x).map p) {d | X.path 0 d = x} :=
        (Measure.map_apply hp (X.coordinate_measurable 0 (measurableSet_singleton x))).symm
      _ = 1 := by rw [hP x]; exact X.initial x
  let Z : Levy.PositiveJumpPaths Ω :=
    ⟨fun t => X.path t ∘ p, fun t => X.leftLimit t ∘ p, Q, hQ,
      fun t => (X.coordinate_measurable t).comp hp, hInit,
      fun w t ht => X.left_limit_correct (p w) t ht,
      fun w t ht => X.no_negative_jump (p w) t ht⟩
  refine ⟨Z,fun _ => rfl,fun _ _ => rfl,⟨fun w t => hX.1 (p w) t,?_,?_⟩,?_,?_,?_⟩
  · intro x s t
    let f : D → ℝ := fun d => X.path (s+t) d-X.path s d
    have hf : Measurable f := (X.coordinate_measurable _).sub (X.coordinate_measurable _)
    change (Q x).map (f ∘ p) = (Q 0).map (X.path t ∘ p)
    exact (hMap x f hf).trans ((hX.2.1 x s t).trans (hMap 0 (X.path t) (X.coordinate_measurable t)).symm)
  · intro x s t
    let f (d : D) (r : {r : Time // r ≤ s}) := X.path r.1 d
    let g (d : D) := X.path (s+t) d-X.path s d
    letI := hQ x
    letI := X.probability x
    change IndepFun (f ∘ p) (g ∘ p) (Q x)
    exact indep_fun_of_marginal_pullback (Q x) (X.law x) p hp (hP x) f g
      (measurable_pi_lambda _ fun _ => X.coordinate_measurable _)
      ((X.coordinate_measurable _).sub (X.coordinate_measurable _)) (hX.2.2 x s t)
  · intro x
    let f (d : D) (s : Time) := X.path s d
    letI := hQ x
    letI := X.probability x
    change IndepFun (ζ ∘ p) (f ∘ p) (Q x)
    exact indep_fun_of_marginal_pullback (Q x) (X.law x) p hp (hP x) ζ f hζ
      (measurable_pi_lambda _ fun _ => X.coordinate_measurable _) (hI x)
  · intro x t θ
    let f (d : D) : Mass := if (t : Mass) < ζ d then
      ENNReal.ofReal (Real.exp (-((θ : ℝ) * (X.path t d-x)))) else 0
    have hf : Measurable f :=
      Measurable.ite (measurableSet_lt measurable_const hζ)
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_const.mul ((X.coordinate_measurable t).sub_const x)).neg))) measurable_const
    change (∫⁻ w, f (p w) ∂Q x) = _
    rw [← lintegral_map hf hp,hP x]
    exact hE x t θ
  · intro x hx t
    change Q (x : ℝ) {w | (t : Mass) < ζ (p w)} = _
    let A : Set D := {d | (t : Mass) < ζ d}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hζ
    calc
      _ = ((Q (x : ℝ)).map p) A := (Measure.map_apply hp hA).symm
      _ = _ := by rw [hP (x : ℝ)]; exact hK x hx t

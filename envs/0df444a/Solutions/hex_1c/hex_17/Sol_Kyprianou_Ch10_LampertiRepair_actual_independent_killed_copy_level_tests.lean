-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_independent_killed_copy_level_tests
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:49:45.765418+00:00
-- url     : https://prove2.me/submissions/ab67ee4f-5ad4-4200-83d5-48df67bdf918

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Theorems.hex_94.hex_18.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_driver_exponential_test_has_finite_real_moment
import Theorems.hex_d6.hex_88.Thm_Kyprianou_Ch10_LampertiRepair_unkilled_levy_past_laplace_from_stationary_independent_increments

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {ξ : Type} [MeasurableSpace ξ]
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (hI : IndependentKilling X ζ) (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (s d q : Time) (B : Set ({r : Time // r ≤ s} → ℝ × ℝ)) (hB : MeasurableSet B) :
    let V (t : Time) (z : ξ) :=
      if (t : Mass) < ζ z then ((X.path t z,0) : ℝ × ℝ) else (0,1)
    let A := {z : ξ | (fun r : {r : Time // r ≤ s} => V r.1 z) ∈ B}
    let G (t : Time) (z : ξ) :=
      if (t : Mass) < ζ z then Real.exp (-((q : ℝ) * X.path t z)) else 0
    (∫ z in A, G (s+d) z ∂X.law 0) =
      Real.exp ((d : ℝ) * Mechanism.psi T q) * ∫ z in A, G s z ∂X.law 0 := by
  let Q := X.law 0
  let V (t : Time) (z : ξ) : ℝ × ℝ :=
    if (t : Mass) < ζ z then (X.path t z,0) else (0,1)
  let A := {z : ξ | (fun r : {r : Time // r ≤ s} => V r.1 z) ∈ B}
  let f (z : ℝ) := Real.exp (-((q : ℝ) * z))
  let G (t : Time) (z : ξ) := if (t : Mass) < ζ z then f (X.path t z) else 0
  let full (z : ξ) (t : Time) := X.path t z
  let obs (p : Time → ℝ) (r : {r : Time // r ≤ s}) : ℝ × ℝ := (p r.1,0)
  let E := full ⁻¹' (obs ⁻¹' B)
  let J (t : Time) := {z : ξ | (t : Mass) < ζ z}
  letI : IsProbabilityMeasure Q := X.probability 0
  have hf : Measurable f := Real.continuous_exp.measurable.comp
    ((measurable_const.mul measurable_id).neg)
  have ho : Measurable obs := measurable_pi_lambda _ (fun r => (measurable_pi_apply r.1).prodMk measurable_const)
  have hfull : Measurable full := measurable_pi_lambda _ X.coordinate_measurable
  have hEv : MeasurableSet (obs ⁻¹' B) := ho hB
  have hE : MeasurableSet E := hfull hEv
  have hJ (u : Time) : MeasurableSet (J u) := measurableSet_lt measurable_const hζ
  have hD (t : Time) : Measurable (V t) :=
    ((X.coordinate_measurable t).prodMk measurable_const).piecewise (hJ t) measurable_const
  have hA : MeasurableSet A := (measurable_pi_lambda _ (fun r : {r : Time // r ≤ s} => hD r.1)) hB
  have hIF : IndepFun ζ full Q := hI 0
  have factor (t : Time) (D : Set (Time → ℝ)) (hD : MeasurableSet D) :
      (∫ w in (full ⁻¹' D) ∩ J t, f (X.path t w) ∂Q) =
        (∫ w in (full ⁻¹' D), f (X.path t w) ∂Q) * (Q (J t)).toReal := by
    let W (ζ' : Mass) : ℝ := (Ioi (t : Mass)).indicator (fun _ => 1) ζ'
    let R (p : Time → ℝ) : ℝ := D.indicator (fun p => f (p t)) p
    have hW : Measurable W := measurable_const.indicator measurableSet_Ioi
    have hR : Measurable R := (hf.comp (measurable_pi_apply t)).indicator hD
    have H := (hIF.symm.comp hR hW).integral_fun_mul_eq_mul_integral
      (hR.comp hfull).aestronglyMeasurable (hW.comp hζ).aestronglyMeasurable
    have eW (w : ξ) : W (ζ w) = (J t).indicator (fun _ => (1:ℝ)) w := rfl
    have eR (w : ξ) : R (full w) = (full ⁻¹' D).indicator (fun w => f (X.path t w)) w := rfl
    have eP (w : ξ) : R (full w) * W (ζ w) =
        ((full ⁻¹' D) ∩ J t).indicator (fun w => f (X.path t w)) w := by
      rw [eR,eW]
      by_cases h₁ : w ∈ full ⁻¹' D <;> by_cases h₂ : w ∈ J t <;> simp [h₁,h₂]
    simp_rw [Function.comp_apply,eP,eR,eW,integral_indicator ((hfull hD).inter (hJ t)),
      integral_indicator (hfull hD),integral_indicator (hJ t),integral_const,
      measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at H
    exact H
  have htEq (u : Time) (hu : s ≤ u) : A ∩ J u = E ∩ J u := by
    ext z
    change _ ∧ z ∈ J u ↔ _ ∧ z ∈ J u
    apply and_congr_left
    intro hz
    have e : (fun r : {r : Time // r ≤ s} => V r.1 z) = obs (full z) :=
      funext fun r => if_pos ((ENNReal.coe_le_coe.mpr (r.2.trans hu)).trans_lt hz)
    change ((fun r : {r : Time // r ≤ s} => V r.1 z) ∈ B) ↔ obs (full z) ∈ B
    rw [e]
  have eval (u : Time) (hu : s ≤ u) : (∫ z in A,G u z ∂Q) =
      (∫ z in E,f (X.path u z) ∂Q) * (Q (J u)).toReal := by
    have e : G u = (J u).indicator (fun w => f (X.path u w)) := by
      funext w
      by_cases hw : w ∈ J u <;> simp [G,J] at hw ⊢ <;> simp [hw]
    rw [e,integral_indicator (hJ u),Measure.restrict_restrict (hJ u),inter_comm (J u) A,htEq u hu]
    exact factor u _ hEv
  have hMul : (Q (J (s+d))).toReal = (Q (J s)).toReal * (Q (J d)).toReal := by
    rw [show Q (J (s+d)) = _ from hK _,show Q (J s) = _ from hK _,show Q (J d) = _ from hK _]
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _),← Real.exp_add,NNReal.coe_add]
    congr 1
    ring
  let obs' (p : {r : Time // r ≤ s} → ℝ) (r : {r : Time // r ≤ s}) : ℝ × ℝ := (p r,0)
  have ho' : Measurable obs' := measurable_pi_lambda _ (fun r => (measurable_pi_apply r).prodMk measurable_const)
  have hΛ := Kyprianou.Ch10.LampertiRepair.unkilled_levy_past_laplace_from_stationary_independent_increments X hX 0 s d q
    (∫ w,f (X.path d w) ∂Q) (obs' ⁻¹' B) (ho' hB) rfl
  change (∫ z in E,f (X.path (s+d) z) ∂Q) =
    (∫ z,f (X.path d z) ∂Q) * ∫ z in E,f (X.path s z) ∂Q at hΛ
  have hmm : (∫ z,f (X.path d z) ∂Q) * (Q (J d)).toReal =
      Real.exp ((d : ℝ) * Mechanism.psi T q) := by
    have H := factor d univ MeasurableSet.univ
    simp only [preimage_univ,univ_inter,Measure.restrict_univ] at H
    rw [← H, ← integral_indicator (hJ d)]
    have h := (Kyprianou.Ch10.LampertiRepair.actual_killed_driver_exponential_test_has_finite_real_moment X ζ hζ T hExp 0 d q).2
    convert h using 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    by_cases hw : w ∈ J d <;> simp [J] at hw ⊢ <;> simp [hw,f]
  change (∫ z in A,G (s+d) z ∂Q) = _
  rw [eval _ le_self_add,eval _ le_rfl,hΛ,hMul,← hmm]
  ring

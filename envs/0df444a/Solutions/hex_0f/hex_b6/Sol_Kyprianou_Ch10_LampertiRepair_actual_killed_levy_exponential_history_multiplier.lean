-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_killed_levy_exponential_history_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:17:56.715222+00:00
-- url     : https://prove2.me/submissions/df21db05-cd98-4202-8008-d409ca9ed547

import Theorems.hex_06.hex_a8.Thm_Kyprianou_Ch10_LampertiRepair_actual_raw_levy_exponential_history_factor
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (s d q : Time) (B : Set ({r : Time // r ≤ s} → ℝ × ℝ)) (hB : MeasurableSet B) :
    let V (t : Time) (w : Ω) := (X.path t w, if (t : Mass) < kill w then (0 : ℝ) else 1)
    let A := {w | (fun r : {r : Time // r ≤ s} => V r.1 w) ∈ B}
    let L (t : Time) (w : Ω) : Mass :=
      if (t : Mass) < kill w then ENNReal.ofReal (Real.exp (-((q : ℝ)*X.path t w))) else 0
    (∫⁻ w in A, L (s+d) w ∂X.law x) =
      ENNReal.ofReal (Real.exp ((d : ℝ)*Mechanism.psi T q)) *
        (∫⁻ w in A, L s w ∂X.law x) := by
  let V (t : Time) (w : Ω) := (X.path t w, if (t : Mass) < kill w then (0 : ℝ) else 1)
  let A := {w | (fun r : {r : Time // r ≤ s} => V r.1 w) ∈ B}
  let P := X.law x
  let E (v : ℝ) := ENNReal.ofReal (Real.exp (-((q : ℝ)*v)))
  let L (t : Time) (w : Ω) : Mass := if (t : Mass) < kill w then E (X.path t w) else 0
  let F := fun w (r : {a : Time // a ≤ s}) => X.path r.1 w
  let F_all := fun w r => X.path r w
  let N := MeasurableSpace.comap F_all inferInstance
  letI : MeasurableSpace Ω := m
  let lift (f : {a : Time // a ≤ s} → ℝ) := fun r => (f r,(0 : ℝ))
  let C := (lift ∘ F) ⁻¹' B
  let S (t : Time) := {w | (t : Mass) < kill w}
  letI : MeasurableSpace Ω := m
  have hE : Measurable E := by unfold E; fun_prop
  have hNm : N ≤ m := measurable_iff_comap_le.1 (measurable_pi_lambda _ X.coordinate_measurable)
  have hcN (r : Time) : Measurable[N] (X.path r) :=
    Measurable.of_comap_le (MeasurableSpace.comap_le_comap_pi (g := fun r w => X.path r w) r)
  have hF : Measurable[N] F :=
    @measurable_pi_lambda Ω _ (fun _ => ℝ) N _ F (fun r => hcN r.1)
  have hLift : Measurable lift :=
    measurable_pi_lambda _ fun r => (measurable_pi_apply r).prodMk measurable_const
  have hC : MeasurableSet[N] C := (hLift.comp hF) hB
  have hCs : MeasurableSet[MeasurableSpace.comap F inferInstance] C :=
    MeasurableSpace.measurableSet_comap.mpr ⟨lift ⁻¹' B,hLift hB,rfl⟩
  have hV (r : Time) : Measurable (V r) :=
    (X.coordinate_measurable r).prodMk
      (Measurable.ite (measurableSet_lt measurable_const hM) measurable_const measurable_const)
  have hAm : MeasurableSet A := (measurable_pi_lambda (fun w (r : {a : Time // a ≤ s}) => V r.1 w) (fun r => hV r.1)) hB
  have hS (r : Time) : MeasurableSet (S r) := measurableSet_lt measurable_const hM
  have hFactor (r : Time) (hr : s ≤ r) :
      (∫⁻ w in A, L r w ∂P) = P (S r) * (∫⁻ w in C, E (X.path r w) ∂P) := by
    let W := C.indicator (fun w => E (X.path r w))
    let J := (Ioi (r : Mass)).indicator (fun _ => (1 : Mass))
    have hj : Measurable J := measurable_const.indicator measurableSet_Ioi
    have hw : Measurable[N] W := (hE.comp (hcN r)).indicator hC
    have hi : IndepFun kill W P :=
      indep_of_indep_of_le_right (hI x) (measurable_iff_comap_le.1 hw)
    have hJW : IndepFun (J ∘ kill) W P := hi.comp hj measurable_id
    have hJ : (∫⁻ w, (J ∘ kill) w ∂P) = P (S r) := by
      change ∫⁻ w, (S r).indicator (fun _ => (1 : Mass)) w ∂P = _
      exact lintegral_indicator_fun_one (hS r)
    have hW : (∫⁻ w, W w ∂P) = ∫⁻ w in C, E (X.path r w) ∂P := lintegral_indicator (hNm _ hC) _
    have hMul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hj.comp hM) (hw.mono hNm le_rfl) hJW
    rw [hJ,hW] at hMul
    rw [← lintegral_indicator hAm]
    refine Eq.trans ?_ hMul
    apply lintegral_congr
    intro w
    by_cases hw : (r : Mass) < kill w
    · have hEq : w ∈ A ↔ w ∈ C := by
        have hpre : (fun a : {a : Time // a ≤ s} => V a.1 w) = lift (F w) := by
          funext a
          have ha : (a.1 : Mass) < kill w :=
            (ENNReal.coe_le_coe.mpr (a.2.trans hr)).trans_lt hw
          simp [V,Killing.atLifetime,encodeKilled,ha,lift,F]
        change (fun a : {a : Time // a ≤ s} => V a.1 w) ∈ B ↔ lift (F w) ∈ B
        rw [hpre]
      by_cases ha : w ∈ A
      · simp [L,hw,W,J,ha,hEq.1 ha]
      · have hh : w ∉ C := fun z => ha (hEq.2 z)
        simp [L,hw,W,J,ha,hh]
    · simp [L,hw,W,J]
  have hSurv :
      P (S (s+d)) = P (S s) * P (S d) := by
    rw [show P (S (s+d)) = _ from hExp (s+d),show P (S s) = _ from hExp s,
        show P (S d) = _ from hExp d, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hP0surv : (X.law 0) (S d) = P (S d) := by
    have H := hK 0 d 0
    have H' : (∫⁻ w, (S d).indicator (fun _ => (1 : Mass)) w ∂X.law 0) =
        ENNReal.ofReal (Real.exp (-((T.killing : ℝ)*(d : ℝ)))) := by
      simpa [S, Set.indicator, Mechanism.psi, Mechanism.jumpIntegrand, mul_comm] using H
    rw [lintegral_indicator_fun_one (hS d)] at H'
    exact H'.trans (hExp d).symm
  have hKilled :
      P (S d) * (∫⁻ w, E (X.path d w) ∂X.law 0) =
        ENNReal.ofReal (Real.exp ((d : ℝ) * Mechanism.psi T q)) := by
    let J := (Ioi (d : Mass)).indicator (fun _ => (1 : Mass))
    let W := fun w => E (X.path d w)
    have hj : Measurable J := measurable_const.indicator measurableSet_Ioi
    have hw : Measurable[N] W := hE.comp (hcN d)
    have hi : IndepFun kill W (X.law 0) :=
      indep_of_indep_of_le_right (hI 0) (measurable_iff_comap_le.1 hw)
    have hJ : (∫⁻ w, (J ∘ kill) w ∂X.law 0) = (X.law 0) (S d) := by
      change ∫⁻ w, (S d).indicator (fun _ => (1 : Mass)) w ∂X.law 0 = _
      exact lintegral_indicator_fun_one (hS d)
    have hMul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hj.comp hM) (hw.mono hNm le_rfl) (hi.comp hj measurable_id)
    rw [hJ,hP0surv] at hMul
    refine hMul.symm.trans ?_
    rw [← hK 0 d q]
    apply lintegral_congr
    intro w
    by_cases H : (d : Mass) < kill w <;> simp [W,J,E,H]
  change (∫⁻ w in A, L (s+d) w ∂P) =
    ENNReal.ofReal (Real.exp ((d : ℝ)*Mechanism.psi T q)) * (∫⁻ w in A, L s w ∂P)
  rw [hFactor _ le_self_add,hFactor _ le_rfl,hSurv,Kyprianou.Ch10.LampertiRepair.actual_raw_levy_exponential_history_factor X hX x s d q C hCs,← hKilled]
  dsimp only [E,P]
  ac_rfl

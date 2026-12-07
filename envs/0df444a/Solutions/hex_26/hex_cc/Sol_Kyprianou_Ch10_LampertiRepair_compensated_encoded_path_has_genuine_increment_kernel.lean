-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.compensated_encoded_path_has_genuine_increment_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:48:16.842484+00:00
-- url     : https://prove2.me/submissions/2c0a11d1-1033-4898-83ed-0e4a858e9e11

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Theorems.hex_87.hex_89.Thm_Kyprianou_Ch10_Grey_weighted_integrals_from_set_integrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Theorems.hex_9c.hex_3f.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_increment_kernel
import Theorems.hex_68.hex_1c.Thm_Kyprianou_Ch10_LampertiRepair_real_killed_level_tests_to_nonnegative
import Theorems.hex_88.hex_34.Thm_Kyprianou_Ch10_LampertiRepair_compensated_history_test_implies_exponential_history_law
import Theorems.hex_c5.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_live_increment_laplace_identity_from_tested_levels
import Theorems.hex_6b.hex_12.Thm_Kyprianou_Ch10_LampertiRepair_surviving_increment_measure_from_negative_laplace

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ : Type} [m : MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) [IsFiniteMeasure P] (V : Time → Ω → ℝ × ℝ)
    (hV : Measurable (fun u : Time × Ω => V u.1 u.2))
    (hSurv : ∀ a b : Time, a ≤ b → {w | (V b w).2 = 0} ⊆ {w | (V a w).2 = 0})
    (X : Levy.PositiveJumpPaths ξ) (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (a b : Time) (hab : a ≤ b)
    (A : Set Ω)
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun w : Ω => fun i : {i : Time // i ≤ a} => V i.1 w) inferInstance] A)
    (hWork : ∀ q : Time, 0 < q → ∀ B : Set Ω,
      MeasurableSet[MeasurableSpace.comap
        (fun w : Ω => fun i : {i : Time // i ≤ a} => V i.1 w) inferInstance] B →
      let H (u : ℝ × Ω) :=
        if (V (Real.toNNReal u.1) u.2).2 = 0 then
          Real.exp (-((q : ℝ) * (V (Real.toNNReal u.1) u.2).1)) else 0
      (∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod (P.restrict B))) ∧
      (∀ t : ℝ, Integrable (fun w => H (t,w)) (P.restrict B)) ∧
      (∀ s ≥ (a : ℝ),
        (∫ w in B, H (s,w) - Mechanism.psi T q * (∫ t in (a : ℝ)..s, H (t,w)) ∂P) =
          ∫ w in B, H (a,w) ∂P)) :
    Measure.map (fun w => (V b w).1 - (V a w).1) (P.restrict (A ∩ {w | (V b w).2 = 0})) =
      P (A ∩ {w | (V a w).2 = 0}) •
        Measure.map (X.path (b-a)) ((X.law 0).restrict {w | (↑(b-a) : Mass) < ζ w}) := by
  let W (w : Ω) (i : {i : Time // i ≤ a}) := V i.1 w
  let S : Set Ω := {w | (V a w).2 = 0}
  let R : Set Ω := {w | (V b w).2 = 0}
  let Z (t : Time) (w : Ω) := (V t w).1
  let μ := Measure.map (X.path (b-a)) ((X.law 0).restrict {w | (↑(b-a) : Mass) < ζ w})
  have hv (t : Time) : Measurable (V t) :=
    hV.comp (measurable_const.prodMk measurable_id)
  have hW : Measurable W := measurable_pi_lambda _ (fun i => hv i.1)
  have hR : MeasurableSet R := (measurable_snd.comp (hv b)) (measurableSet_singleton 0)
  have hZb : Measurable (Z b) := measurable_fst.comp (hv b)
  have hD : Measurable (fun w => Z b w - Z a w) := hZb.sub (measurable_fst.comp (hv a))
  have hHMeas (r : Time) : Measurable (fun u : ℝ × Ω =>
        if (V (Real.toNNReal u.1) u.2).2 = 0 then
          Real.exp (-((r : ℝ) * (V (Real.toNNReal u.1) u.2).1)) else 0) := by
    have hV' : Measurable (fun u : ℝ × Ω => V (Real.toNNReal u.1) u.2) :=
      hV.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
    exact (Real.continuous_exp.measurable.comp
      ((measurable_fst.comp hV').const_mul _).neg).piecewise
        ((measurable_snd.comp hV') (measurableSet_singleton 0)) measurable_const
  let m₀ : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance
  have hm₀ : m₀ ≤ m := measurable_iff_comap_le.mp hW
  have ha₀ : @Measurable Ω (ℝ × ℝ) m₀ _ (V a) :=
    (measurable_pi_apply (⟨a,le_rfl⟩ : {i : Time // i ≤ a})).comp (comap_measurable W)
  have hS : MeasurableSet[m₀] S := (measurable_snd.comp ha₀) (measurableSet_singleton 0)
  have hZa : @Measurable Ω ℝ m₀ _ (Z a) := measurable_fst.comp ha₀
  have hSR : R ⊆ S := hSurv a b hab
  obtain ⟨_,hμ⟩ := Kyprianou.Ch10.LampertiRepair.actual_killed_increment_kernel X ζ hζ T hExp (b-a)
  refine @Kyprianou.Ch10.LampertiRepair.surviving_increment_measure_from_negative_laplace Ω m P A R (fun w => Z b w - Z a w) hD μ (P (A ∩ S))
    (measure_ne_top P _) ?_ ?_
  · intro q hq
    have H := (hμ (Real.toNNReal q)).1
    rw [Real.coe_toNNReal _ hq.le] at H
    simpa only [neg_mul] using H
  · intro q hq
    let r : Time := Real.toNNReal q
    have hr : (r : ℝ) = q := Real.coe_toNNReal _ hq.le
    let H (u : ℝ × Ω) :=
      if (V (Real.toNNReal u.1) u.2).2 = 0 then
        Real.exp (-((r : ℝ) * (V (Real.toNNReal u.1) u.2).1)) else 0
    have hab' : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
    let C : ℝ := Mechanism.psi T r * ((b : ℝ)-(a : ℝ))
    have hTests (B : Set Ω) (hB : MeasurableSet[m₀] B) :
        (∫⁻ w in B, R.indicator (fun w => ENNReal.ofReal (Real.exp (-q * Z b w))) w ∂P) =
          ∫⁻ w in B, S.indicator (fun w => ENNReal.ofReal (Real.exp (C - q * Z a w))) w ∂P := by
      obtain ⟨hJ,hEach,hTest⟩ := hWork r (Real.toNNReal_pos.mpr hq) B hB
      have eB : (fun w => H ((b : ℝ),w)) = R.indicator (fun w => Real.exp (-q * Z b w)) := by
        funext w
        by_cases hw : w ∈ R <;> simp [H,hr,R,Z,Set.indicator,neg_mul] at *
      have eA : (fun w => H ((a : ℝ),w)) = S.indicator (fun w => Real.exp (-q * Z a w)) := by
        funext w
        by_cases hw : w ∈ S <;> simp [H,hr,S,Z,Set.indicator,neg_mul] at *
      have h := @Kyprianou.Ch10.LampertiRepair.compensated_history_test_implies_exponential_history_law Ω m P _ H (hHMeas r) B (a : ℝ) (b : ℝ)
        (Mechanism.psi T r) hab' hJ hEach hTest
      exact @Kyprianou.Ch10.LampertiRepair.real_killed_level_tests_to_nonnegative Ω m P S R B (Z a) (Z b) q C
        (eA ▸ hEach (a : ℝ)) (eB ▸ hEach (b : ℝ)) (by simpa only [eB,eA] using h)
    have ht := @Kyprianou.Ch10.LampertiRepair.live_increment_laplace_identity_from_tested_levels Ω m P m₀ hm₀ S R hS hR hSR
      (Z a) (Z b) hZa hZb q C hTests A hA
    have hC : C = (((b-a : Time) : ℝ) * Mechanism.psi T r) := by
      rw [NNReal.coe_sub hab]
      exact mul_comm _ _
    have he := (hμ r).2
    rw [hr] at he
    simp only [neg_mul] at *
    rw [ht, he, ← hC, mul_comm]

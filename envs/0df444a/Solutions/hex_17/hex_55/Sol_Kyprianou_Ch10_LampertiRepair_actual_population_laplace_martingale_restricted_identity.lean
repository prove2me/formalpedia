-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_population_laplace_martingale_restricted_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:54:43.30642+00:00
-- url     : https://prove2.me/submissions/61383b74-ed94-4084-89b7-c7d5b793d2c5

import Theorems.hex_85.hex_93.Thm_Kyprianou_Ch10_LampertiRepair_scalar_right_derivative_integrates
import Theorems.hex_da.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_actual_branching_restricted_laplace_right_derivative
import Theorems.hex_1a.hex_0d.Thm_Kyprianou_Ch10_LampertiRepair_branching_generator_kernel_continuous_bounded
import Theorems.hex_63.hex_b6.Thm_Kyprianou_Ch10_LampertiRepair_restricted_continuous_population_reward_right_continuous
import Theorems.hex_70.hex_cd.Thm_Kyprianou_Ch10_LampertiRepair_finite_population_real_laplace_continuous_in_parameter
import Theorems.hex_2c.hex_9d.Thm_Kyprianou_Ch10_LampertiRepair_actual_branching_restricted_laplace_real
import Theorems.hex_7d.hex_87.Thm_Kyprianou_Ch10_Grey_population_markov_restricted_law
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Mathlib.Analysis.Calculus.Deriv.Comp

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 450000

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hLap : ∀ (x t q : Time), laplace Y x t q =
      expNegMass (u (t:ℝ) q).toNNReal (x : Mass))
    (x q : Time) (hq : 0 < q) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (A : Set Ω)
    (hA : MeasurableSet[naturalPast Y a.toNNReal] A)
    (H : ℝ × Ω → Mass) (hH : Measurable H)
    (hVersion : ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w) :
    (∫ w in A, (expNegMass q (Y.process b.toNNReal w)).toReal ∂Y.law x) -
      (∫ w in A, (expNegMass q (Y.process a.toNNReal w)).toReal ∂Y.law x) =
    ∫ t in a..b, ∫ w in A, Mechanism.psi T q *
      ((Y.process t.toNNReal w).toReal *
        Real.exp (-((q : ℝ) * (Y.process t.toNNReal w).toReal))) ∂Y.law x := by

  let P := (Y.law x).restrict A
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  letI : IsFiniteMeasure P := by dsimp [P]; infer_instance
  let F (t : ℝ) := ∫ w, (expNegMass q (Y.process t.toNNReal w)).toReal ∂P
  let K (z : Mass) := Mechanism.psi T q * (z.toReal * Real.exp (-((q : ℝ) * z.toReal)))
  let G (t : ℝ) := ∫ w, K (Y.process t.toNNReal w) ∂P
  let X := Y.process a.toNNReal
  let μ := P.map X
  have hX : Measurable X := Y.measurable_coordinate _
  letI : IsFiniteMeasure μ := P.isFiniteMeasure_map X
  have hT (t : ℝ) (ht : a ≤ t) : (a.toNNReal + (t-a).toNNReal : Time) = t.toNNReal := by
    rw [← Real.toNNReal_add ha (sub_nonneg.mpr ht)]
    congr 1
    ring
  have hF : ContinuousOn F (Icc a b) := by
    let J (v : ℝ) := ∫ m, (if m = ⊤ then 0 else Real.exp (-(v*m.toReal))) ∂μ
    have hucont : ContinuousOn (fun s => u s q) (Ici (0:ℝ)) :=
      fun s hs => ((hu.2 s hs q).2).continuousWithinAt
    have hv (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ u (t-a) q :=
      (hu.2 (t-a) (sub_nonneg.mpr ht.1) q).1
    have Hu : ContinuousOn (fun t => u (t-a) q) (Icc a b) :=
      hucont.comp ((continuous_id.sub continuous_const).continuousOn)
        (fun t ht => sub_nonneg.mpr ht.1)
    have HJ := Kyprianou.Ch10.LampertiRepair.finite_population_real_laplace_continuous_in_parameter μ
    apply (HJ.comp Hu hv).congr
    intro t ht
    let r := (u (t-a) q).toNNReal
    have hr : (r : ℝ) = u (t-a) q := Real.coe_toNNReal _ (hv t ht)
    have hδ : (((t-a).toNNReal : Time) : ℝ) = t-a :=
      Real.coe_toNNReal _ (sub_nonneg.mpr ht.1)
    have e := Kyprianou.Ch10.LampertiRepair.actual_branching_restricted_laplace_real Y hB hM u hLap x a.toNNReal
      (t-a).toNNReal q A hA
    rw [hT t ht.1, hδ] at e
    change F t = J (u (t-a) q)
    rw [show F t = ∫ w, (expNegMass r (X w)).toReal ∂P from e]
    have hm : Measurable (fun m => (expNegMass r m).toReal) := by
      exact (Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul ENNReal.measurable_toReal).neg))).ennreal_toReal
    rw [← integral_map hX.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with m
    by_cases hn : m = ⊤
    · simp [expNegMass, J, hn]
    · simp [expNegMass, J, hn, ENNReal.toReal_ofReal (Real.exp_nonneg _), hr]
  obtain ⟨hK, C, hC⟩ := Kyprianou.Ch10.LampertiRepair.branching_generator_kernel_continuous_bounded (Mechanism.psi T q)
    (q : ℝ) (NNReal.coe_pos.mpr hq)
  obtain ⟨hGm, hGr, hGb⟩ :=
    Kyprianou.Ch10.LampertiRepair.restricted_continuous_population_reward_right_continuous Y hY x A H hH hVersion K hK C hC
  have hGI (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable G volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact Measure.integrableOn_of_bounded
      (measure_Ioc_lt_top.ne) hGm.aestronglyMeasurable (Eventually.of_forall hGb)
  have hD (t : ℝ) (ht : t ∈ Ico a b) : HasDerivWithinAt F (G t) (Ici t) t := by
    have ht0 : 0 ≤ t := ha.trans ht.1
    have hmono := (Kyprianou.Ch10.Grey.population_natural_past Y).1
    have hAt : MeasurableSet[naturalPast Y t.toNNReal] A :=
      hmono (Real.toNNReal_mono ht.1) A hA
    have D := Kyprianou.Ch10.LampertiRepair.actual_branching_restricted_laplace_right_derivative Y hB hM T u hu hLap
      x t.toNNReal q hq A hAt
    have Dx := D.comp_of_eq t ((hasDerivWithinAt_id t (Ici t)).sub_const t)
      (show MapsTo (fun z : ℝ => z-t) (Ici t) (Ici 0) from fun z hz => by change 0 ≤ z-t; exact sub_nonneg.mpr hz)
      (by simp)
    have D' : HasDerivWithinAt
        (fun z : ℝ => ∫ w, (expNegMass q
          (Y.process (t.toNNReal + (z-t).toNNReal) w)).toReal ∂P) (G t) (Ici t) t := by
      simpa only [mul_one, Function.comp_def, id_eq, G, K, P] using Dx
    apply D'.congr_of_mem
    · intro z hz
      have hsum : (t.toNNReal + (z-t).toNNReal : Time) = z.toNNReal := by
        rw [← Real.toNNReal_add ht0 (sub_nonneg.mpr hz)]
        congr 1
        ring
      change F z = ∫ w, (expNegMass q (Y.process (t.toNNReal + (z-t).toNNReal) w)).toReal ∂P
      rw [hsum]
    · exact mem_Ici.mpr (le_refl t)
  exact Kyprianou.Ch10.LampertiRepair.scalar_right_derivative_integrates F G a b hab hF hGm hGI (fun t _ => hGr t) hD

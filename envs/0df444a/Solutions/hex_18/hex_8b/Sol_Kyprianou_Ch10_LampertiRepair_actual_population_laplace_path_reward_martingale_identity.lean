-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_population_laplace_path_reward_martingale_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:28:06.716721+00:00
-- url     : https://prove2.me/submissions/1496cdf6-5f33-4324-8882-5518828d3807

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Theorems.hex_17.hex_55.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_laplace_martingale_restricted_identity
import Theorems.hex_b7.hex_2b.Thm_Kyprianou_Ch10_LampertiRepair_finite_population_time_reward_integral_commutes_with_history
import Theorems.hex_1a.hex_0d.Thm_Kyprianou_Ch10_LampertiRepair_branching_generator_kernel_continuous_bounded
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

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
    ∫ w in A, (∫ t in a..b, Mechanism.psi T q *
      ((H (t,w)).toReal * Real.exp (-((q : ℝ) * (H (t,w)).toReal)))) ∂Y.law x := by
  let K (z : Mass) := Mechanism.psi T q * (z.toReal * Real.exp (-((q : ℝ) * z.toReal)))
  obtain ⟨hK, C, hC⟩ := Kyprianou.Ch10.LampertiRepair.branching_generator_kernel_continuous_bounded (Mechanism.psi T q)
    (q : ℝ) (NNReal.coe_pos.mpr hq)
  calc
    _ = ∫ t in a..b, ∫ w in A, K (Y.process t.toNNReal w) ∂Y.law x :=
      Kyprianou.Ch10.LampertiRepair.actual_population_laplace_martingale_restricted_identity Y hB hM hY T u hu hLap x q hq a b ha hab A hA H hH hVersion
    _ = _ := Kyprianou.Ch10.LampertiRepair.finite_population_time_reward_integral_commutes_with_history Y x A H hH hVersion K hK.measurable C hC a b hab

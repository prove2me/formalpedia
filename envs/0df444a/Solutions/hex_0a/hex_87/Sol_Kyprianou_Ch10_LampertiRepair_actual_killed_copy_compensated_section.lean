-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_killed_copy_compensated_section
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:55:28.9477+00:00
-- url     : https://prove2.me/submissions/4fb5c44e-2acf-4af6-b9d1-accfd3134f87

import Theorems.hex_60.hex_2d.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_copy_joint_moments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring
import Theorems.hex_eb.hex_dd.Thm_Kyprianou_Ch10_LampertiRepair_exponential_history_law_implies_compensated_test
import Theorems.hex_1c.hex_17.Thm_Kyprianou_Ch10_LampertiRepair_actual_independent_killed_copy_level_tests

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {ξ : Type} [MeasurableSpace ξ]
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (hI : IndependentKilling X ζ) (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (q : Time) :
    let Q := X.law 0
    let V (t : Time) (z : ξ) :=
      if (t : Mass) < ζ z then ((X.path t z,0) : ℝ × ℝ) else (0,1)
    let G (u : ℝ × ξ) :=
      let t := Real.toNNReal u.1
      if (t : Mass) < ζ u.2 then Real.exp (-((q : ℝ) * X.path t u.2)) else 0
    ∀ a b : Time, a ≤ b →
      ∀ C : Set ξ, MeasurableSet[MeasurableSpace.comap
        (fun z : ξ => fun r : {r : Time // r ≤ a} => V r.1 z) inferInstance] C →
      (∫ z in C, G (b,z) - Mechanism.psi T q * (∫ t in (a : ℝ)..(b : ℝ), G (t,z)) ∂Q) =
        ∫ z in C, G (a,z) ∂Q := by
  let Q := X.law 0
  let V (t : Time) (z : ξ) : ℝ × ℝ := if (t : Mass) < ζ z then (X.path t z,0) else (0,1)
  let W (t : Time) (z : ξ) :=
    if (t : Mass) < ζ z then Real.exp (-((q : ℝ) * X.path t z)) else 0
  let G (u : ℝ × ξ) := W (Real.toNNReal u.1) u.2
  letI : IsProbabilityMeasure Q := X.probability 0
  obtain ⟨_,hGt,hJ⟩ := Kyprianou.Ch10.LampertiRepair.actual_killed_copy_joint_moments X hXJ ζ hζ T hExp q

  dsimp only
  intro a b hab C hC
  obtain ⟨B,hB,rfl⟩ := hC
  let A := {z : ξ | (fun r : {r : Time // r ≤ a} => V r.1 z) ∈ B}
  have hab' : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
  refine Kyprianou.Ch10.LampertiRepair.exponential_history_law_implies_compensated_test Q G A (a : ℝ) (b : ℝ) (Mechanism.psi T q) hab'
    ((hJ _ _).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
    ((hGt (b : ℝ)).integrableOn) ?_
  intro t ht
  let u := Real.toNNReal t
  have hu : (u : ℝ) = t := Real.coe_toNNReal _ (a.coe_nonneg.trans ht.1)
  have haut : a ≤ u := NNReal.coe_le_coe.mp (hu.symm ▸ ht.1)
  have H := Kyprianou.Ch10.LampertiRepair.actual_independent_killed_copy_level_tests X hX ζ hζ T hExp hI hK a (u-a) q B hB
  change (∫ z in A,W (a+(u-a)) z ∂Q) =
    Real.exp (((u-a : Time) : ℝ) * Mechanism.psi T q) * ∫ z in A,W a z ∂Q at H
  rw [add_tsub_cancel_of_le haut,NNReal.coe_sub haut,hu,mul_comm (t-a)] at H
  simpa only [G,Real.toNNReal_coe] using H

-- Prove2me | solution 1 for Kyprianou.Ch06.measurableRightGridApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:51:16.101126+00:00
-- url     : https://prove2.me/submissions/0ad616fb-2f42-42ea-8afb-ff35eea816eb

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

theorem solution :
    ∃ (idx : Nat → NNReal → Nat) (grid : Nat → Nat → NNReal),
      (∀ k, Measurable (idx k)) ∧
      (∀ t k, t ≤ grid k (idx k t)) ∧
      (∀ t, Tendsto (fun k => grid k (idx k t)) atTop (𝓝[Set.Ici t] t)) := by
  let idx : Nat → NNReal → Nat := fun k t => Nat.ceil ((k+1 : Real) * (t : Real))
  let grid : Nat → Nat → NNReal := fun k n => (n : NNReal) / (k+1 : NNReal)
  refine ⟨idx, grid, ?_, ?_, ?_⟩
  · intro k
    exact Nat.measurable_ceil.comp (by fun_prop)
  · intro t k
    change t ≤ (idx k t : NNReal) / (k+1 : NNReal)
    rw [le_div_iff₀ (by positivity)]
    have h : (t : Real) * (k+1 : Real) ≤ (idx k t : Real) := by
      simpa [idx, mul_comm] using Nat.le_ceil ((k+1 : Real) * (t : Real))
    exact_mod_cast h
  · intro t
    have hlo (k : Nat) : (t : Real) ≤ (grid k (idx k t) : Real) := by
      change (t : Real) ≤ (idx k t : Real) / (k+1 : Real)
      rw [le_div_iff₀ (by positivity)]
      have h := Nat.le_ceil ((k+1 : Real) * (t : Real))
      simpa [idx, mul_comm] using h
    have hhi (k : Nat) : (grid k (idx k t) : Real) ≤ (t : Real) + 1/(k+1 : Real) := by
      change (idx k t : Real) / (k+1 : Real) ≤ _
      rw [div_le_iff₀ (by positivity)]
      have h := Nat.ceil_lt_add_one (a := (k+1 : Real) * (t : Real)) (by positivity)
      dsimp [idx]
      calc
        _ ≤ (k+1 : Real) * (t : Real) + 1 := h.le
        _ = _ := by field_simp
    have hzero : Tendsto (fun k : Nat => (1 : Real)/(k+1 : Real)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real))
    have hupper : Tendsto (fun k : Nat => (t : Real) + 1/(k+1 : Real))
        atTop (𝓝 (t : Real)) := by simpa using tendsto_const_nhds.add hzero
    have hreal := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hupper hlo hhi
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun k => ?_⟩
    · exact NNReal.tendsto_coe.mp hreal
    · exact_mod_cast hlo k

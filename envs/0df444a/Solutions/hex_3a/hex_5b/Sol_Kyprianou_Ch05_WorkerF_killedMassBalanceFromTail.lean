-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.killedMassBalanceFromTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:28:46.098809+00:00
-- url     : https://prove2.me/submissions/3bf5995c-9331-4fff-a1e3-2b7a4528c820

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Use complement additivity of the finite potential and its total mass to obtain the exact killed passage mass balance. -/
theorem solution
    (V : Measure ℝ) [IsFiniteMeasure V] (eta : ℝ) (he : 0 < eta)
    (hMass : V univ = (ENNReal.ofReal eta)⁻¹)
    (C : ℝ → ENNReal) (hC : ∀ x, C x ≠ ⊤)
    (ht : ∀ x, 0 ≤ x → (C x).toReal = eta*(V (Ioi x)).toReal) :
    ∀ x, 0 ≤ x → C x + ENNReal.ofReal eta * V (Iic x) = 1 := by
  intro x hx
  have hsum := measure_add_measure_compl (μ := V) (measurableSet_Iic (a := x))
  rw [compl_Iic] at hsum
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),hMass,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal he.le] at hr
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨hC x,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩)
    ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_add (hC x) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal he.le,ENNReal.toReal_one,ht x hx,
    ← mul_add,add_comm (V (Ioi x)).toReal,hr,mul_inv_cancel₀ (ne_of_gt he)]

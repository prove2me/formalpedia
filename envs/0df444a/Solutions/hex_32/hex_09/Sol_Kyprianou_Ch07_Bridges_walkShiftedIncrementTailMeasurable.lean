-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.walkShiftedIncrementTailMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:53:00.915744+00:00
-- url     : https://prove2.me/submissions/b0e1a0e1-fd92-471d-880a-69c9e1d30224

import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (S : Nat → Omega → Real)
    (n k : Nat) :
    let m (i : Nat) := MeasurableSpace.comap (fun w => S (i+1) w-S i w)
      (inferInstance : MeasurableSpace Real)
    Measurable[⨆ i ≥ n, m i] (fun w => S (n+k) w-S n w) := by
  dsimp only
  induction k with
  | zero => simpa using (measurable_const (a:=(0:Real)) :
      Measurable[⨆ i ≥ n, MeasurableSpace.comap (fun w => S (i+1) w-S i w)
        (inferInstance : MeasurableSpace Real)] (fun _ : Omega => (0:Real)))
  | succ k ih =>
    have hD : Measurable[⨆ i ≥ n, MeasurableSpace.comap
        (fun w => S (i+1) w-S i w) (inferInstance : MeasurableSpace Real)]
        (fun w => S (n+k+1) w-S (n+k) w) := by
      apply Measurable.of_comap_le
      exact le_iSup_of_le (n+k) (le_iSup_of_le (Nat.le_add_right n k) le_rfl)
    have he : (fun w => S (n+(k+1)) w-S n w) =
        fun w => (S (n+k) w-S n w)+(S (n+k+1) w-S (n+k) w) := by
      funext w
      rw [← Nat.add_assoc]
      ring
    rw [he]
    exact ih.add hD

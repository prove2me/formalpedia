-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.completedMaximumEpochAEMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:37:58.832405+00:00
-- url     : https://prove2.me/submissions/a4bd1b00-040a-4c35-ac58-082d1c0ee9a2

import Theorems.hex_2d.hex_0b.Thm_Kyprianou_Ch06_Bridges_completedEpochNearMaximumThresholdsV2
import Theorems.hex_c6.hex_6d.Thm_Kyprianou_Ch06_Bridges_nearMaximumEpochDenseObservationsV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- Completed maximum epochs are almost surely measurable by the
countable threshold formula, including a maximum only at a left limit. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real)
    (e : Omega → NNReal) (high : Omega → Real)
    (he : Measurable e) (hX : ∀ t, Measurable (X t))
    (hh : AEMeasurable high P)
    (hend : AEMeasurable (fun w => X (e w) w) P)
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hne : ∀ᵐ w ∂P, ∀ eps : Real, 0 < eps →
      ∃ u : NNReal, u ≤ e w ∧ high w - eps < X u w) :
    AEMeasurable (fun w => sSup {r : NNReal | r ≤ e w ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
        |(u : Real) - (r : Real)| < eps ∧ high w - eps < X u w}) P := by
  classical
  let q := TopologicalSpace.denseSeq NNReal
  have hq : Dense (range q) := TopologicalSpace.denseRange_denseSeq NNReal
  let H := hh.mk high
  let E := hend.mk (fun w => X (e w) w)
  have hmH : Measurable H := hh.measurable_mk
  have hmE : Measurable E := hend.measurable_mk
  let A (n : Nat) (w : Omega) := H w - 1 / ((n : Real) + 1)
  have hmA (n : Nat) : Measurable (A n) := hmH.sub measurable_const
  let V (n k : Nat) (w : Omega) : Real :=
    if q k ≤ e w ∧ A n w < X (q k) w then (q k : Real) else 0
  have hmV (n k : Nat) : Measurable (V n k) := by
    apply Measurable.ite
    · exact (measurableSet_le measurable_const he).inter
        (measurableSet_lt (hmA n) (hX (q k)))
    · exact measurable_const
    · exact measurable_const
  let B (n : Nat) (w : Omega) : Real :=
    max (if A n w < E w then (e w : Real) else 0)
      (⨆ k : Nat, V n k w)
  have hmB (n : Nat) : Measurable (B n) :=
    (Measurable.ite (measurableSet_lt (hmA n) hmE) he.coe_nnreal_real
      measurable_const).max (Measurable.iSup (hmV n))
  have hm : Measurable (fun w => (⨅ n : Nat, B n w).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (Measurable.iInf hmB)
  apply hm.aemeasurable.congr
  filter_upwards [hRC, hne, hh.ae_eq_mk, hend.ae_eq_mk] with w hRw hnew hHw hEw
  have h1 := Kyprianou.Ch06.Bridges.completedEpochNearMaximumThresholdsV2
    (fun u => X u w) (e w) (high w) hnew
  dsimp only at h1
  have h2 (n : Nat) :
      sSup {v : Real | ∃ u : NNReal, (u : Real) = v ∧
        u ≤ e w ∧ high w - 1 / ((n : Real) + 1) < X u w} = B n w := by
    rw [Kyprianou.Ch06.Bridges.nearMaximumEpochDenseObservationsV2
      (fun u => X u w) (e w) (high w - 1 / ((n : Real) + 1)) q hq hRw
      (hnew _ (by positivity))]
    simp only [B, V, A, H, E, ← hHw, ← hEw]
  have h3 := congrArg Real.toNNReal h1
  simpa only [Real.toNNReal_coe, h2] using h3.symm

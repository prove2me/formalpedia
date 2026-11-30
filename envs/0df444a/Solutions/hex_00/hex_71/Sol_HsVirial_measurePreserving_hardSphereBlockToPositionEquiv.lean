-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereBlockToPositionEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:09.930872+00:00
-- url     : https://prove2.me/submissions/8f6c84ca-9915-438c-815d-d5a03b316d2f

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (n : Nat) :
    MeasurePreserving (hardSphereBlockToPositionEquiv n)
      (volume : Measure (Fin n → Fin 3 → ℝ))
      (volume : Measure (Fin n → HSPosition 3)) := by
  let e := MeasurableEquiv.piCongrRight
    (fun _ : Fin n => MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have h : MeasurePreserving e.symm
      (volume : Measure (Fin n → HSPosition 3))
      (volume : Measure (Fin n → Fin 3 → ℝ)) := by
    change MeasurePreserving
      (MeasurableEquiv.piCongrRight
        (fun _ : Fin n => (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm))
      volume volume
    exact volume_preserving_pi
      (fun _ : Fin n =>
        EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  have h' := MeasurePreserving.symm e.symm h
  change MeasurePreserving e volume volume
  exact h'
end HsVirial

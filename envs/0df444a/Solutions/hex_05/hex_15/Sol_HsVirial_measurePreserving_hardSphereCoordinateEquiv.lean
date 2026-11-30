-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereCoordinateEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:59.571542+00:00
-- url     : https://prove2.me/submissions/eb4bd449-0e28-43d1-9ec1-05f00447292f

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_79.hex_e4.Thm_HsVirial_measurePreserving_curry_pi


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (k : Nat) :
    MeasurePreserving (hardSphereCoordinateEquiv k)
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ)) := by
  let e₁ := MeasurableEquiv.piCongrRight
    (fun _ : Fin (k - 1) =>
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
  let e₂ := (MeasurableEquiv.curry (Fin (k - 1)) (Fin 3) ℝ).symm
  have h₁ : MeasurePreserving e₁
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure (Fin (k - 1) → Fin 3 → ℝ)) := by
    exact volume_preserving_pi
      (fun _ : Fin (k - 1) =>
        EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  have h₂ : MeasurePreserving e₂
      (volume : Measure (Fin (k - 1) → Fin 3 → ℝ))
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ)) := by
    exact measurePreserving_curry_pi (μ := (volume : Measure ℝ))
  change MeasurePreserving (e₁.trans e₂) volume volume
  exact h₁.trans h₂
end HsVirial

-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereReindexedBlockCoordinateEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:33:02.156017+00:00
-- url     : https://prove2.me/submissions/0c03f700-f335-48e7-932a-698d9c1c463b

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_6c.hex_2a.Thm_HsVirial_measurePreserving_hardSphereBlockCoordinateEquiv

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {n m q : Nat} (e : Fin (m * 2 + q) ≃ Fin n) :
    MeasurePreserving (hardSphereReindexedBlockCoordinateEquiv e)
      (volume : Measure (Fin n → HSPosition 3))
      (volume : Measure ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3))) := by
  have hReindex : MeasurePreserving
      (MeasurableEquiv.piCongrLeft
        (fun _ : Fin n => HSPosition 3) e).symm := by
    exact MeasurePreserving.symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Fin n => HSPosition 3) e)
      (volume_measurePreserving_piCongrLeft
        (fun _ : Fin n => HSPosition 3) e)
  change MeasurePreserving
    ((MeasurableEquiv.piCongrLeft
      (fun _ : Fin n => HSPosition 3) e).symm.trans
      (hardSphereBlockCoordinateEquiv m q)) volume volume
  exact hReindex.trans (measurePreserving_hardSphereBlockCoordinateEquiv m q)
end HsVirial

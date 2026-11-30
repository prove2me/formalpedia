-- Prove2me | solution 1 for HsVirial.hardSphereTreeRegion_volume_le_flatProductBallRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:12.201857+00:00
-- url     : https://prove2.me/submissions/80643cbe-c514-40c1-91fe-13d53a3a6334

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_c8.hex_a8.Thm_HsVirial_measurableSet_hardSphereFlatProductBallRegion
import Theorems.hex_75.hex_03.Thm_HsVirial_hardSphereTreeRegion_subset_flatDifferencePreimage
import Theorems.hex_65.hex_62.Thm_HsVirial_measurePreserving_hardSphereTreeFlatDifferenceMap

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    (volume : Measure (HardSphereConfiguration k 3))
        (hardSphereTreeRegion T) ≤
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ))
        (hardSphereFlatProductBallRegion (k - 1)) := by
  let hmap := measurePreserving_hardSphereTreeFlatDifferenceMap hT
  have hsubset := hardSphereTreeRegion_subset_flatDifferencePreimage hT
  calc
    (volume : Measure (HardSphereConfiguration k 3))
        (hardSphereTreeRegion T) ≤
      (volume : Measure (HardSphereConfiguration k 3))
        ((hardSphereTreeFlatDifferenceMap hT) ⁻¹'
          hardSphereFlatProductBallRegion (k - 1)) :=
      measure_mono hsubset
    _ = (Measure.map (hardSphereTreeFlatDifferenceMap hT)
          (volume : Measure (HardSphereConfiguration k 3)))
        (hardSphereFlatProductBallRegion (k - 1)) := by
      rw [Measure.map_apply hmap.measurable
        (measurableSet_hardSphereFlatProductBallRegion (k - 1))]
    _ = (volume : Measure (Fin (k - 1) × Fin 3 → ℝ))
        (hardSphereFlatProductBallRegion (k - 1)) := by
      rw [hmap.map_eq]
end HsVirial

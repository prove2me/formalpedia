-- Prove2me | solution 1 for HsVirial.hardSphereTreeRegion_real_volume_le_kappa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:11.027408+00:00
-- url     : https://prove2.me/submissions/d2f98009-88f3-421a-be80-365dff9dfd72

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_69.hex_50.Thm_HsVirial_hardSphereFlatProductBallRegion_volume
import Theorems.hex_0b.hex_20.Thm_HsVirial_hardSphereTreeRegion_volume_le_flatProductBallRegion
import Theorems.hex_f2.hex_73.Thm_HsVirial_hardSphereFlatProductBallRegion_measure_ne_top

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
    (volume : Measure (HardSphereConfiguration k 3)).real
        (hardSphereTreeRegion T) ≤ hardSphereKappa ^ (k - 1) := by
  calc
    (volume : Measure (HardSphereConfiguration k 3)).real
        (hardSphereTreeRegion T) ≤
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ)).real
        (hardSphereFlatProductBallRegion (k - 1)) :=
      ENNReal.toReal_mono
        (hardSphereFlatProductBallRegion_measure_ne_top (k - 1))
        (hardSphereTreeRegion_volume_le_flatProductBallRegion hT)
    _ = hardSphereKappa ^ (k - 1) :=
      hardSphereFlatProductBallRegion_volume (k - 1)
end HsVirial

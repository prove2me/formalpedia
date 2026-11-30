-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereForkPackingRawBlockMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:16.435491+00:00
-- url     : https://prove2.me/submissions/810a8559-6827-48ac-a26c-1eb108a3b62c

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_02.hex_e8.Thm_HsVirial_measurePreserving_hardSphereReindexedBlockCoordinateEquiv
import Theorems.hex_b3.hex_4b.Thm_HsVirial_measurePreserving_hardSphereTreeDifferencePositionMap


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
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    MeasurePreserving (hardSphereForkPackingRawBlockMap hT hP)
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure ((Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3))) := by
  change MeasurePreserving
    ((hardSphereReindexedBlockCoordinateEquiv
      (hardSphereForkPackingIndexEquiv hT hP)) ∘
      (hardSphereTreeDifferencePositionMap hT)) volume volume
  exact (measurePreserving_hardSphereReindexedBlockCoordinateEquiv
    (hardSphereForkPackingIndexEquiv hT hP)).comp
    (measurePreserving_hardSphereTreeDifferencePositionMap hT)
end HsVirial

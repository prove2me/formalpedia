-- Prove2me | solution 1 for HsVirial.hardSphereForkPackingBlockMap_complement_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:43.024955+00:00
-- url     : https://prove2.me/submissions/fc407c22-43d4-4732-a31d-3f6d909c73a7

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_d3.hex_13.Thm_HsVirial_hardSphereForkPackingRawBlockMap_flat_apply
import Theorems.hex_ae.hex_90.Thm_HsVirial_hardSphereForkPackingFlatReversed_complement
import Theorems.hex_46.hex_f2.Thm_HsVirial_hardSphereForkPackingSignedBlockMap_complement_apply
import Theorems.hex_eb.hex_17.Thm_HsVirial_hardSphereTreeDifferencePositionMap_apply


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
    (hP : hardSphereForkPacking T P)
    (r : HardSphereConfiguration k 3)
    (i : Fin (hardSphereForkPackingComplementCard hT hP)) :
    (hardSphereForkPackingBlockMap hT hP r).2 i =
      hardSphereTreeDifferencePositionMap hT r
        (hardSphereForkPackingIndexEquiv hT hP
          (Fin.natAdd (P.card * 2) i)) := by
  change (hardSphereForkPackingSignedBlockMap hT hP
    (hardSphereForkPackingRawBlockMap hT hP r)).2 i = _
  rw [hardSphereForkPackingSignedBlockMap_complement_apply,
    hardSphereForkPackingFlatReversed_complement,
    hardSphereForkPackingRawBlockMap_flat_apply,
    hardSphereTreeDifferencePositionMap_apply]
  rfl
end HsVirial

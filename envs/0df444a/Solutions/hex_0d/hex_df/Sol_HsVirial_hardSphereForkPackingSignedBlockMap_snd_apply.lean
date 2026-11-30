-- Prove2me | solution 1 for HsVirial.hardSphereForkPackingSignedBlockMap_snd_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:35.022244+00:00
-- url     : https://prove2.me/submissions/6b4dd333-310f-4d06-aa86-c7051b8bc63a

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_d6.hex_81.Thm_HsVirial_hardSphereBlockCoordinateEquiv_snd_apply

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
    (z : (Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3))
    (i : Fin P.card) :
    ((hardSphereForkPackingSignedBlockMap hT hP z).1 i).2 =
      hardSphereApplyReversal
        (hardSphereForkPackingFlatReversed hT hP
          (Fin.castAdd (hardSphereForkPackingComplementCard hT hP)
            (@finProdFinEquiv P.card 2 (i, 1))))
        ((hardSphereBlockCoordinateEquiv P.card
          (hardSphereForkPackingComplementCard hT hP)).symm z
          (Fin.castAdd (hardSphereForkPackingComplementCard hT hP)
            (@finProdFinEquiv P.card 2 (i, 1)))) := by
  change ((hardSphereBlockCoordinateEquiv P.card
      (hardSphereForkPackingComplementCard hT hP)
      (hardSphereForkPackingFlatSignMap hT hP
        ((hardSphereBlockCoordinateEquiv P.card
          (hardSphereForkPackingComplementCard hT hP)).symm z))).1 i).2 = _
  rw [hardSphereBlockCoordinateEquiv_snd_apply]
  rfl
end HsVirial

-- Prove2me | solution 1 for TwoDegenerateGraphs.sum_pairTypeGroup_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:06.124263+00:00
-- url     : https://prove2.me/submissions/75aa0f6a-c978-4edd-a5f9-5ac15d4eba11

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy

set_option autoImplicit true
open TwoDegenerateGraphs
open Filter Finset SimpleGraph
open scoped Topology
namespace TwoDegenerateGraphs
theorem _root_.solution
    {parentCount dimension : ℕ}
    (parents : Fin parentCount → HammingWord dimension)
    (coordinate : Fin dimension) :
    (∑ bitType : PairBitType,
      (pairTypeGroup parents coordinate bitType).card) =
      parentCount.choose 2 := by
  classical
  have hmaps :
      (((Finset.univ : Finset (PairLayer parentCount 1)) :
        Set (PairLayer parentCount 1))).MapsTo
          (pairCoordinateBitType parents coordinate)
          (Finset.univ : Finset PairBitType) := by
    intro pair _
    exact Finset.mem_univ _
  have hpartition := Finset.card_eq_sum_card_fiberwise hmaps
  have hpairs :
      (Finset.univ : Finset (PairLayer parentCount 1)).card =
        parentCount.choose 2 := by
    rw [Finset.card_univ, pairLayer_card_succ parentCount 0,
      pairLayer_card_zero]
  calc
    (∑ bitType : PairBitType,
        (pairTypeGroup parents coordinate bitType).card) =
      (Finset.univ : Finset (PairLayer parentCount 1)).card := by
        simpa [pairTypeGroup] using hpartition.symm
    _ = parentCount.choose 2 := hpairs
end TwoDegenerateGraphs

-- Prove2me | solution 1 for HsVirial.hardSphereTreeParentEdgeFinset_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:08.055508+00:00
-- url     : https://prove2.me/submissions/d3d41c23-956b-4b0e-b72f-843ba7a8a737

import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Theorems.hex_65.hex_10.Thm_HsVirial_hardSphereTreeParentEdgeFinset_subset
import Theorems.hex_87.hex_0a.Thm_HsVirial_hardSphereTreeParentEdgeFinset_card
import Theorems.hex_93.hex_2e.Thm_HsVirial_hardSphereTreeEdgeFinset_card

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    hardSphereTreeParentEdgeFinset hT = T := by
  apply Finset.eq_of_subset_of_card_le (hardSphereTreeParentEdgeFinset_subset hT)
  rw [hardSphereTreeParentEdgeFinset_card hT, hardSphereTreeEdgeFinset_card hT]
end HsVirial

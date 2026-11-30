-- Prove2me | solution 1 for HsVirial.hardSphereTreeParentEdge_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:23.65003+00:00
-- url     : https://prove2.me/submissions/db17dea5-dcd6-4522-8945-5bf58b10c810

import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Theorems.hex_be.hex_71.Thm_HsVirial_hardSphereTreeParent_mem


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
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) :
    hardSphereTreeParentEdge hT i ∈ T := by
  exact hardSphereTreeParent_mem hT i
end HsVirial

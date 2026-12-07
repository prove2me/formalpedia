-- Prove2me | solution 2 for BKAR.AcyclicEdgeSetData.toForest_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:35.175616+00:00
-- url     : https://prove2.me/submissions/fb9d6bf7-31b6-4742-9cd6-ab109af2b378

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Definitions.hex_35.hex_8b.Def_BKAR_Forest
import Definitions.hex_b9.hex_a6.Def_BKAR_ForestGraph
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.AcyclicEdgeSetData
open EdgePath
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution {S : Finset (Edge V)} (data : AcyclicEdgeSetData S) :
    data.toForest.edges = S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

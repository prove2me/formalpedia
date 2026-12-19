-- Prove2me | solution 1 for P06_ActualIncidenceTreeSplitResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T17:43:57.399234+00:00
-- url     : https://prove2.me/submissions/03e06b81-bb02-420d-a3ed-b9d4b2356249

import Definitions.hex_ce.hex_3a.Def_P06_ActualIncidenceTreeSplit

set_option autoImplicit false

open TreewidthEncoding
open TreewidthEncoding.ActualIncidenceSplit

/-- A real finite tree decomposition of the signed-occurrence incidence graph
produces actual variable/clause side maps and a valid split-CNF semantics.
The balance bounds apply to all incidence vertices, not selected endpoints. -/
theorem solution {V C T : Type*}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype T] [DecidableEq T]
    (clauses : C → List (V × Bool))
    (D : TreewidthEncoding.FiniteTreeDecomposition (occurrenceGraph clauses) T) :
    TreeDecompositionIncidenceSplitStatement clauses D := by
  exact treeDecomposition_incidence_split_iff clauses D

#check _root_.solution
#print axioms _root_.solution

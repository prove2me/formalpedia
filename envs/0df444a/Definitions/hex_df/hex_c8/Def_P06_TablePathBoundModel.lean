-- Prove2me | Definitions.hex_df.hex_c8.Def_P06_TablePathBoundModel
-- name    : P06_TablePathBoundModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T13:59:55.732359+00:00
-- url     : https://prove2.me/theorems/dfc88456-5f90-5783-accc-8d1a6a60e7f2
-- title:
--   Canonical normalized table subtables
-- statement:
--   A table is a canonical subtable when every row belongs to the published normalized adjacency table.
-- source:
--   Published P06_EncodedQbfBlockerModel and a direct strict-rank induction for its actual TableRun relation.

import Definitions.hex_fd.hex_83.Def_P06_EncodedQbfBlockerModel

set_option autoImplicit false

namespace P06TablePathBound
open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG

/-- A canonical table subtable contains only rows emitted by the published
    normalized table constructor. -/
def CanonicalTableSubtable (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (table : List (EncodedRow cnf w x)) : Prop :=
  ∀ row, row ∈ table → row ∈ normalizedRows cnf w x hw hx

end P06TablePathBound



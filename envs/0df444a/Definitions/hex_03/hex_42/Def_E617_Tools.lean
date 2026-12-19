-- Prove2me | Definitions.hex_03.hex_42.Def_E617_Tools
-- name    : E617_Tools
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:37:50.621974+00:00
-- url     : https://prove2.me/theorems/03423053-af84-56de-b89f-8f76c96eefb6
-- title:
--   Erdős 617: neighbourhoods
-- statement:
--   Neighbours $\mathrm{nb}(v,W)$ and non-neighbours $\mathrm{nn}(v,W)$ of a vertex in a set, used in the formal proof of Erdős Problem 617 for $r = 6$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Tools.lean

import Mathlib
import Definitions.hex_46.hex_96.Def_E617_Basic

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Neighbours of `v` in `W`. -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (W : Finset V) : Finset V :=
  (W.erase v).filter (G.Adj v)

/-- Non-neighbours of `v` in `W`, other than `v`. -/
def nn (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (W : Finset V) : Finset V :=
  (W.erase v).filter (fun w => ¬ G.Adj v w)

end Erdos617



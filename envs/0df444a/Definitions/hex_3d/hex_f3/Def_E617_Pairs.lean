-- Prove2me | Definitions.hex_3d.hex_f3.Def_E617_Pairs
-- name    : E617_Pairs
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:38:19.199969+00:00
-- url     : https://prove2.me/theorems/3df3f215-fb42-51af-b403-da8d6f97d3b5
-- title:
--   Erdős 617: a set minus two vertices
-- statement:
--   The set $N \setminus \{p,q\}$, used in the formal proof of Erdős Problem 617 for $r = 6$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Pairs.lean

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The set `N` without `p` and `q`. -/
def rest2 (N : Finset V) (p q : V) : Finset V := (N.erase p).erase q

end Erdos617



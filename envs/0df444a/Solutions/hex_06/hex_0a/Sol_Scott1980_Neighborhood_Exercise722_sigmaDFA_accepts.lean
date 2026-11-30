-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:13:07.584763+00:00
-- url     : https://prove2.me/submissions/759f50b9-1127-4316-b1f2-662fdcb967d1

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution : sigmaDFA.accepts = Set.univ :=
  Set.eq_univ_of_forall fun _ => Set.mem_univ _
end Scott1980.Neighborhood.Exercise722

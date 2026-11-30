-- Prove2me | solution 1 for DirectedUnitInterval.monotone_of_directed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:19:52.525329+00:00
-- url     : https://prove2.me/submissions/6de8c37f-5505-4aa1-a893-53848282704f

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Theorems.hex_fd.hex_93.Thm_DirectedUnitInterval_isDipath_identityPath

set_option autoImplicit true
open scoped unitInterval
universe u
open DirectedUnitInterval
namespace DirectedUnitInterval
theorem _root_.solution (f : D(I, I)) : Monotone f :=
  fun _ _ h => (f.directed_toFun IdentityPath isDipath_identityPath) h
end DirectedUnitInterval

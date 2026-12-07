-- Prove2me | solution 2 for Formalism.Q3.sgn_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:49.103766+00:00
-- url     : https://prove2.me/submissions/90b13d93-2f6b-4dc5-9a30-56da0762f46e

import Mathlib
import Definitions.hex_d9.hex_f8.Def_Formalism_CMTypeGalois_StatementGroup
import Definitions.hex_f9.hex_40.Def_Formalism_CMTypeGalois_CMTypeFrobenius_KroneckerMeaning
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.Q3
open ZMod
theorem solution : sgn 1 = 1 := by 
  first | rfl | exact map_one _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega

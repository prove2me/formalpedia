-- Prove2me | solution 2 for Formalism.FrobeniusOrbits.Orbits.chD_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:36:26.219196+00:00
-- url     : https://prove2.me/submissions/583dbe50-1f0a-4982-b48f-f8ae9aa96ccb

import Mathlib
import Definitions.hex_48.hex_6b.Def_Formalism_FrobeniusOrbits_HostOrbitsPlaces
import Definitions.hex_53.hex_a4.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CoprimeTwoPow
import Definitions.hex_59.hex_d6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Galois
import Definitions.hex_b5.hex_c3.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Orbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open Formalism Formalism.FrobeniusOrbits
open Formalism.FrobeniusOrbits.Orbits
theorem solution (e : ℕ) (g : GG e) : chD e g = g.1.2 := by 
  rfl

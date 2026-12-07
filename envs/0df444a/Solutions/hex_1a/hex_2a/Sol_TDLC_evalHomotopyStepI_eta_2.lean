-- Prove2me | solution 2 for TDLC.evalHomotopyStepI_eta
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:42:58.342793+00:00
-- url     : https://prove2.me/submissions/b69a41ca-f7d7-4291-83ca-3e02b71ee887

import Definitions.hex_a2.hex_c5.Def_TDLC_Solution
set_option autoImplicit true
open TDLC
universe u
theorem solution {A B : Type u} (f : A → B) :
    (evalHomotopyStepI (@HomotopyStepI.eta A B)).family f = Step.eta f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
-- name    : V7_Proofs_Stage6StrictDeterministic_HSelection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:13:34.895861+00:00
-- url     : https://prove2.me/theorems/e470da56-41b3-5323-b51a-f0b76d0ec995
-- title:
--   HSelection
-- statement:
--   Definitions and structural lemmas for HSelection, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HSelection.lean

import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
set_option autoImplicit true
namespace V7.Stage6StrictDeterministic
def traceDisplacementBound (x0 : StrictPoint) : StrictTranscript → ℝ
  | [] => 0
  | obs :: trace => max (obs.point 0 - x0 0) (traceDisplacementBound x0 trace)
def postTranscriptH (method : StrictLocalMethod) (N : ℕ)
    (trace : StrictTranscript) : ℝ :=
  max (traceDisplacementBound method.x0 trace)
      (method.output N trace 0 - method.x0 0) + 1
end V7.Stage6StrictDeterministic



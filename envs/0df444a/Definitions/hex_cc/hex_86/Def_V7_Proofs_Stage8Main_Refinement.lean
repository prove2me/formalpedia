-- Prove2me | Definitions.hex_cc.hex_86.Def_V7_Proofs_Stage8Main_Refinement
-- name    : V7_Proofs_Stage8Main_Refinement
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:13:48.92999+00:00
-- url     : https://prove2.me/theorems/cc866878-db43-54fe-aaac-cec082c90e0a
-- title:
--   Refinement
-- statement:
--   Definitions and structural lemmas for Refinement, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean

import Definitions.hex_0c.hex_a2.Def_V7_Proofs_Stage8Main_Controller
set_option autoImplicit true
namespace V7.Stage8Main
def reportsTrace (reports : List (TrialReport d)) : List (Observation d) :=
  reports.flatMap TrialReport.trace
end V7.Stage8Main



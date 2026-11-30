-- Prove2me | Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
-- name    : V7_Proofs_Stage3BelowTwoS3F_Ledger
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:23:38.375117+00:00
-- url     : https://prove2.me/theorems/6e570e43-1848-4bc0-8534-ff98fbf1289f
-- title:
--   Ledger
-- statement:
--   Definitions and structural lemmas for Ledger, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
set_option autoImplicit true
namespace V7.Stage3BelowTwoS3F
noncomputable def chainChecks (first : Observation d) : List (Observation d) →
    List (ObservableGuardCheck d)
  | [] => []
  | obs :: rest => cocoCheck first obs :: chainChecks obs rest
end V7.Stage3BelowTwoS3F



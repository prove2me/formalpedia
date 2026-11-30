-- Prove2me | Definitions.hex_03.hex_b3.Def_V7_Proofs_Stage3BelowTwo_Dual
-- name    : V7_Proofs_Stage3BelowTwo_Dual
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:05:00.26084+00:00
-- url     : https://prove2.me/theorems/03b35e0b-7f6d-4709-b262-a6618358ff46
-- title:
--   Dual
-- statement:
--   Definitions and structural lemmas for Dual, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwo/Dual.lean

import Definitions.hex_e9.hex_af.Def_V7_Proofs_Stage3BelowTwo_Identity
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage3BelowTwo
noncomputable def freeX (b : ScalarMatrix) (B : VectorSeq d) : VectorSeq d :=
  fun k => Nat.rec (B 0)
    (fun j previous => previous - weightedSum (j + 2) (b (j + 1)) B) k
end V7.Stage3BelowTwo
namespace V7
end V7



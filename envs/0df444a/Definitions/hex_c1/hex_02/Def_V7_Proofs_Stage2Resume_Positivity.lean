-- Prove2me | Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
-- name    : V7_Proofs_Stage2Resume_Positivity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:55:12.30105+00:00
-- url     : https://prove2.me/theorems/c10204ef-8764-46b1-afa9-03771b00b83e
-- title:
--   Positivity
-- statement:
--   Definitions and structural lemmas for Positivity, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Positivity.lean

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
set_option autoImplicit true
namespace V7
namespace Stage2Resume
open scoped BigOperators
noncomputable def amortizationConstant (a : ℝ) : ℝ :=
  1 + 4 / (1 - (2 : ℝ) ^ (-a)) ^ (2 : ℕ)
end Stage2Resume
end V7



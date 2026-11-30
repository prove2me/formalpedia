-- Prove2me | Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
-- name    : O3_Stage9Theta
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:11:12.197777+00:00
-- url     : https://prove2.me/theorems/c984e1a7-a3b1-5f09-81fd-afccf41d627a
-- title:
--   Stage9 Theta
-- statement:
--   Definitions and structural lemmas for Stage9 Theta, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
namespace O3
noncomputable def stage9Theta (n i : ℕ) : ℝ :=
  if i = 0 then ogmgThetaZero n else ogmgThetaTail (n - i)
noncomputable def stage9Kappa (n i : ℕ) : ℝ :=
  if i = 0 then 1 else (stage9Theta n 0) ^ 2 / (2 * (stage9Theta n i) ^ 2)
noncomputable def stage9Delta (n i : ℕ) : ℝ :=
  stage9Kappa n (i + 1) - stage9Kappa n i
end O3



-- Prove2me | Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
-- name    : V7_Proofs_Stage6StrictDeterministic_ScalarHard
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:14:41.484156+00:00
-- url     : https://prove2.me/theorems/c5c103cf-c0ef-41d5-9ff5-fd25bcbda899
-- title:
--   Scalar Hard
-- statement:
--   Definitions and structural lemmas for Scalar Hard, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
set_option autoImplicit true
namespace V7.Stage6StrictDeterministic
noncomputable def hardValue (eps H z : ℝ) : ℝ :=
  let g := 2 * eps
  if z ≤ H then -g * z
  else if z ≤ 3 * H then -g * z + (g / (2 * H)) * (z - H) ^ 2
  else g * z - 4 * g * H
noncomputable def hardSlope (eps H z : ℝ) : ℝ :=
  let g := 2 * eps
  if z ≤ H then -g else if z ≤ 3 * H then g * (z / H - 2) else g
noncomputable def clippedCoordinate (H z : ℝ) : ℝ :=
  min 1 (max (-1) (z / H - 2))
end V7.Stage6StrictDeterministic



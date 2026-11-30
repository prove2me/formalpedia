-- Prove2me | Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
-- name    : V7_Proofs_Stage5AboveTwoLower_Parameters
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:59:18.094077+00:00
-- url     : https://prove2.me/theorems/b5c9bc93-1cb2-49ca-b920-306bcd26eb9c
-- title:
--   Parameters
-- statement:
--   Definitions and structural lemmas for Parameters, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
set_option autoImplicit true
namespace V7.Stage5AboveTwoLower
noncomputable def kernelR0 (p : ℝ) (d : ℕ) : ℝ :=
  min p (3 * Real.log d)
noncomputable def kernelTheta (p : ℝ) (d : ℕ) : ℝ :=
  1 + (kernelR0 p d - 2) / (4 * kernelR0 p d)
end V7.Stage5AboveTwoLower



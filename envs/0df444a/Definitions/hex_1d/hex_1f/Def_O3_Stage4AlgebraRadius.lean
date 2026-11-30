-- Prove2me | Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
-- name    : O3_Stage4AlgebraRadius
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:10:21.142246+00:00
-- url     : https://prove2.me/theorems/1d1f387d-6294-5fc4-a65f-ca08128ca077
-- title:
--   Stage4 Algebra Radius
-- statement:
--   Definitions and structural lemmas for Stage4 Algebra Radius, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
set_option autoImplicit true
namespace O3
noncomputable def belowWeightIncrement (M tau : ℝ) (k : ℕ) : ℝ :=
  belowWeight M tau (k + 1) - belowWeight M tau k
noncomputable def belowBarycenter {d : ℕ} (A a : ℝ)
    (x v : Point d) : Point d :=
  (A + a)⁻¹ • (A • x + a • v)
noncomputable def belowPhi {d : ℕ} (p lambda : ℝ)
    (f : Point d → ℝ) (x0 x : Point d) : ℝ :=
  f x + lambda * quadraticRegularizer p x0 x
end O3



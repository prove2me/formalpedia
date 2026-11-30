-- Prove2me | Definitions.hex_32.hex_c5.Def_V7_Proofs_Stage3BelowTwo_Geometry
-- name    : V7_Proofs_Stage3BelowTwo_Geometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:00:26.115525+00:00
-- url     : https://prove2.me/theorems/32c581bf-0f54-4e10-adb5-42f755309949
-- title:
--   Geometry
-- statement:
--   Definitions and structural lemmas for Geometry, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwo/Geometry.lean

import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Definitions.hex_e6.hex_1e.Def_O3_Stage2BelowGeometry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Operator.Asymptotics
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage3BelowTwo
noncomputable def pairingCLM (g : Point d) : Point d →L[ℝ] ℝ :=
  ∑ i : Fin d, (g i) • ContinuousLinearMap.proj i
end V7.Stage3BelowTwo
namespace V7
end V7



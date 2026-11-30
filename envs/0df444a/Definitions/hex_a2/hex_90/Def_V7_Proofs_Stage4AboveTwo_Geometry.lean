-- Prove2me | Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
-- name    : V7_Proofs_Stage4AboveTwo_Geometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:58:12.098883+00:00
-- url     : https://prove2.me/theorems/a290a335-8272-4488-9094-7974ddc7fe6c
-- title:
--   Geometry
-- statement:
--   Definitions and structural lemmas for Geometry, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/Geometry.lean

import Definitions.hex_72.hex_f8.Def_V7_AboveTwoStatements
import Definitions.hex_08.hex_0e.Def_O3_GeometryExperimental
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage4AboveTwo
noncomputable def pairingCLM (g : Point d) : Point d →L[ℝ] ℝ :=
  ∑ i : Fin d, (g i) • ContinuousLinearMap.proj i
end V7.Stage4AboveTwo
namespace V7
end V7



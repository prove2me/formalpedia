-- Prove2me | Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
-- name    : V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:08:31.883524+00:00
-- url     : https://prove2.me/theorems/c4d5d129-26dd-45cd-b336-6f0e23a53993
-- title:
--   Origin Frechet
-- statement:
--   Definitions and structural lemmas for Origin Frechet, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AFinalRepair/OriginFrechet.lean

import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Mathlib.Analysis.InnerProductSpace.NormPow
set_option autoImplicit true
open scoped BigOperators
open Asymptotics
namespace V7.Stage5AboveTwoLower.S5AFinalRepair
open S5ARepair
noncomputable def lpAmbientConstant (s : ℝ) (d : ℕ) : ℝ :=
  ↑(NNReal.rpow (d : NNReal)
    (1 / ENNReal.ofReal s).toReal)
end V7.Stage5AboveTwoLower.S5AFinalRepair



-- Prove2me | Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
-- name    : V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:58:37.821632+00:00
-- url     : https://prove2.me/theorems/aa877947-4185-5cdc-bdf8-982a17e88287
-- title:
--   Infimal Locality
-- statement:
--   Definitions and structural lemmas for Infimal Locality, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/InfimalLocality.lean

import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
set_option autoImplicit true
namespace V7.Stage5AboveTwoLower.S5ARepair
noncomputable def smoothingCost (kernel : SmoothingKernelData p d)
    (chi : ℝ) (ell : Point d → ℝ) (x v : Point d) : ℝ :=
  ell (x + v) + chi * kernel.phi ((1 / chi) • v)
def IsInfimalMinimizer (kernel : SmoothingKernelData p d)
    (chi : ℝ) (ell : Point d → ℝ) (x v : Point d) : Prop :=
  ∀ w, smoothingCost kernel chi ell x v ≤ smoothingCost kernel chi ell x w
end V7.Stage5AboveTwoLower.S5ARepair



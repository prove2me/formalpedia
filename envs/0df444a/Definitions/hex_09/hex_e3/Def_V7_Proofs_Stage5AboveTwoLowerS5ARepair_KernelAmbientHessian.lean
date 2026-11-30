-- Prove2me | Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
-- name    : V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:06:07.524051+00:00
-- url     : https://prove2.me/theorems/09e30af3-f995-4f82-b84c-a0511bc5dabb
-- title:
--   Kernel Ambient Hessian
-- statement:
--   Definitions and structural lemmas for Kernel Ambient Hessian, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelAmbientHessian.lean

import Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
set_option autoImplicit true
namespace V7.Stage5AboveTwoLower.S5ARepair
noncomputable def kernelHessianCoord (r theta : ℝ) (x : Point d) (i : Fin d) :
    Point d →L[ℝ] ℝ :=
  (4 * theta * O3.Experimental.scalarJ r (x i)) •
      ((2 * theta / r - 1) *
        (O3.lpPower r x) ^ (2 * theta / r - 2)) • lpPowerFDeriv r x +
    (4 * theta * (O3.lpPower r x) ^ (2 * theta / r - 1)) •
      ((r - 1) * |x i| ^ (r - 2)) •
        (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ)
noncomputable def kernelHessian (r theta : ℝ) (x : Point d) :
    Point d →L[ℝ] Point d :=
  ContinuousLinearMap.pi (fun i ↦ kernelHessianCoord r theta x i)
end V7.Stage5AboveTwoLower.S5ARepair



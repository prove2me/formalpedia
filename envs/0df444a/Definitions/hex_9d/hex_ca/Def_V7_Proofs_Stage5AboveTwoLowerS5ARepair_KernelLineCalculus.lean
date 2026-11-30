-- Prove2me | Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
-- name    : V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:02:30.607797+00:00
-- url     : https://prove2.me/theorems/9dca3910-f03e-4187-b3ce-0c54a6fab963
-- title:
--   Kernel Line Calculus
-- statement:
--   Definitions and structural lemmas for Kernel Line Calculus, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelLineCalculus.lean

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage5AboveTwoLower.S5ARepair
open O3.Stage2RouteA
noncomputable def kernelLine (r theta : ℝ) (x h : Point d) (t : ℝ) : ℝ :=
  lowerKernelPhi r theta (x + t • h)
noncomputable def kernelLineGradient (r theta : ℝ)
    (x h : Point d) (t : ℝ) : ℝ :=
  4 * theta * (linePower r x h t) ^ (2 * theta / r - 1) *
    linePowerPair r x h t
noncomputable def kernelLineHessian (r theta : ℝ)
    (x h : Point d) (t : ℝ) : ℝ :=
  4 * theta *
    ((2 * theta - r) * (linePower r x h t) ^ (2 * theta / r - 2) *
        (linePowerPair r x h t) ^ (2 : ℕ) +
      (r - 1) * (linePower r x h t) ^ (2 * theta / r - 1) *
        weightedSquareSum r x h t)
end V7.Stage5AboveTwoLower.S5ARepair



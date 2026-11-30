-- Prove2me | Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
-- name    : V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:03:13.196699+00:00
-- url     : https://prove2.me/theorems/f9d953dc-bdae-58a3-a254-09278aaac870
-- title:
--   Kernel Ambient Nonzero
-- statement:
--   Definitions and structural lemmas for Kernel Ambient Nonzero, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelAmbientNonzero.lean

import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage5AboveTwoLower.S5ARepair
noncomputable def pairingCLM (g : Point d) : Point d →L[ℝ] ℝ :=
  ∑ i : Fin d, (g i) • ContinuousLinearMap.proj i
noncomputable def lpPowerFDeriv (r : ℝ) (x : Point d) : Point d →L[ℝ] ℝ :=
  r • pairingCLM (O3.powerDualityMap r x)
noncomputable def kernelGradientVector (r theta : ℝ) (x : Point d) : Point d :=
  (4 * theta * (O3.lpPower r x) ^ (2 * theta / r - 1)) •
    O3.powerDualityMap r x
noncomputable def kernelFDeriv (r theta : ℝ) (x : Point d) :
    Point d →L[ℝ] ℝ := pairingCLM (kernelGradientVector r theta x)
end V7.Stage5AboveTwoLower.S5ARepair



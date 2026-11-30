-- Prove2me | Definitions.hex_59.hex_dd.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_PrimalEnergy
-- name    : V7_Proofs_Stage4AboveTwoPrimalRepair_PrimalEnergy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:04:34.193549+00:00
-- url     : https://prove2.me/theorems/59dd0e13-c2a7-4ce4-85f5-914462273365
-- title:
--   Primal Energy
-- statement:
--   Definitions and structural lemmas for Primal Energy, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoPrimalRepair/PrimalEnergy.lean

import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
set_option autoImplicit true
namespace V7.Stage4AboveTwoPrimalRepair
noncomputable def primalPotential (p : ℝ) (n : ℕ)
    (data : AbovePrimalPhaseData p d n) (z : Point d) : ℝ :=
  aboveH p z -
    data.u 0 * FunctionBregman data.oracle.value data.oracle.gradient
      z (data.x 0) -
    (∑ k ∈ Finset.range n,
      data.dw (k + 1) * FunctionBregman data.oracle.value data.oracle.gradient
        z (data.x (k + 1))) -
    (∑ k ∈ Finset.range n,
      data.u k *
        (FunctionBregman data.oracle.value data.oracle.gradient
            (data.x k) (data.x (k + 1)) -
          (1 / 2) *
            (lpNorm (conjugateExponent p)
              (data.oracle.gradient (data.x k) -
                data.oracle.gradient (data.x (k + 1)))) ^ (2 : ℕ))) -
    (∑ k ∈ Finset.range n,
      (FunctionBregman (aboveHstar p) (aboveMirrorMap p)
          (data.s k) (data.s (k + 1)) -
        aboveUniformConstant p *
          (lpNorm p (data.v (k + 1) - data.v k)) ^ p))
noncomputable def primalResidual (p : ℝ) (n : ℕ)
    (data : AbovePrimalPhaseData p d n) : ℝ :=
  ∑ k ∈ Finset.range n,
    ((data.u k / 2) *
        (lpNorm (conjugateExponent p)
          (data.oracle.gradient (data.x k) -
            data.oracle.gradient (data.x (k + 1)))) ^ (2 : ℕ) +
      aboveUniformConstant p *
        (lpNorm p (data.v (k + 1) - data.v k)) ^ p +
      data.dw k * pairing
        (data.oracle.gradient (data.x k) -
          data.oracle.gradient (data.x (k + 1)))
        (data.v (k + 1) - data.v k))
end V7.Stage4AboveTwoPrimalRepair
namespace V7
end V7



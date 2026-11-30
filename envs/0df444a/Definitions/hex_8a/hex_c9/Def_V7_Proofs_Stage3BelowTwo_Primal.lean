-- Prove2me | Definitions.hex_8a.hex_c9.Def_V7_Proofs_Stage3BelowTwo_Primal
-- name    : V7_Proofs_Stage3BelowTwo_Primal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:01:45.620801+00:00
-- url     : https://prove2.me/theorems/8ac9b0cc-e0ba-438b-9f82-8d4eabf652a5
-- title:
--   Primal
-- statement:
--   Definitions and structural lemmas for Primal, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwo/Primal.lean

import Definitions.hex_32.hex_c5.Def_V7_Proofs_Stage3BelowTwo_Geometry
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage3BelowTwo
noncomputable def primalPotential (p : ℝ) (n : ℕ)
    (data : BelowPrimalData p d n) : ℝ :=
  belowH p data.z -
    data.u 0 * FunctionBregman data.oracle.value data.oracle.gradient
      data.z (data.x 0) -
    (∑ k ∈ Finset.range n,
      data.dw (k + 1) * FunctionBregman data.oracle.value data.oracle.gradient
        data.z (data.x (k + 1))) -
    (∑ k ∈ Finset.range n,
      data.u k *
        (FunctionBregman data.oracle.value data.oracle.gradient
            (data.x k) (data.x (k + 1)) -
          (1 / 2) *
            (lpNorm (conjugateExponent p)
              (data.oracle.gradient (data.x k) -
                data.oracle.gradient (data.x (k + 1)))) ^ (2 : ℕ))) -
    (∑ k ∈ Finset.range n,
      (FunctionBregman (belowHstar p) (belowMirrorMap p)
          (data.s k) (data.s (k + 1)) -
        (1 / 2) * (lpNorm p (data.v k - data.v (k + 1))) ^ (2 : ℕ)))
noncomputable def primalResidual (p : ℝ) (n : ℕ)
    (data : BelowPrimalData p d n) : ℝ :=
  ∑ k ∈ Finset.range n,
    ((data.u k / 2) *
        (lpNorm (conjugateExponent p)
          (data.oracle.gradient (data.x k) -
            data.oracle.gradient (data.x (k + 1)))) ^ (2 : ℕ) +
      (1 / 2) * (lpNorm p (data.v k - data.v (k + 1))) ^ (2 : ℕ) +
      data.dw k * O3.pairing
        (data.oracle.gradient (data.x k) -
          data.oracle.gradient (data.x (k + 1)))
        (data.v (k + 1) - data.v k))
end V7.Stage3BelowTwo
namespace V7
end V7



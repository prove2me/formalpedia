-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.IsOrthonormal.apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:11.665454+00:00
-- url     : https://prove2.me/submissions/11c17c32-a4e7-4c11-b92c-fe0248e24959

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
namespace GlobalTheory.FiniteOrders
namespace IsOrthonormal
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι K V}
    (hb : IsOrthonormal h b) (x y : V) : h x y = ∑ i, b.repr x i * star (b.repr y i) := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
    hb _ _, smul_eq_mul, mul_ite, mul_one, mul_zero, starRingEnd_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]
end IsOrthonormal
end GlobalTheory.FiniteOrders

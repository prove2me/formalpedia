-- Prove2me | solution 1 for GlobalTheory.PowerSeriesAdicEval.algHom_ext_of_isHausdorff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:11:20.816944+00:00
-- url     : https://prove2.me/submissions/5f27301f-8c38-4c73-8487-911fb3946ce8

import Mathlib
import Definitions.hex_ac.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfIsHausdorff
import Theorems.hex_5e.hex_f1.Thm_GlobalTheory_PowerSeriesAdicEval_algHom_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerSeriesAdicEval
open PowerSeries
namespace GlobalTheory.PowerSeriesAdicEval
theorem _root_.solution {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal A) [h : IsHausdorff I A] (f f' : PowerSeries R →ₐ[R] A)
    (hX : f PowerSeries.X = f' PowerSeries.X) (hy : f PowerSeries.X ∈ I) : f = f' := by
  apply AlgHom.ext
  intro F
  rw [← sub_eq_zero]
  refine IsHausdorff.haus h _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have e := F.eq_X_pow_mul_shift_add_trunc n
  set G : PowerSeries R := PowerSeries.mk fun i => PowerSeries.coeff (i + n) F
  have : f F - f' F = f PowerSeries.X ^ n * (f G - f' G) := by
    conv_lhs => rw [e]
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, algHom_coe, algHom_coe, ← hX]
    ring
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hy n)
end GlobalTheory.PowerSeriesAdicEval

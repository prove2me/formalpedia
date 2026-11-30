-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_form_abb3a0487700
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:09:01.083798+00:00
-- url     : https://prove2.me/submissions/e9d3ec26-a1d3-44a5-a37d-3d453e64fdc6

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
import Theorems.hex_b3.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_mul_70cdbf5fe58f
import Theorems.hex_e2.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_pow_mem_pow_mul_e7c76fc03cc4
import Theorems.hex_f9.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_pow_00dbb9ca9e29
import Theorems.hex_c4.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_sum_10844647f9fe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {A : Type u} [CommRing A] [IsLocalRing A] {I : Ideal A}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution {d : ℕ} {x y : A} (hx : x ∈ I ^ d) (hy : y ∈ I ^ d) (D : ℕ) (r : ℕ → A) :
    cls I (d * D) (∑ i ∈ Finset.range (D + 1), r i * x ^ i * y ^ (D - i)) =
      ∑ i ∈ Finset.range (D + 1),
        algebraMap A (FibreCone I) (r i) * cls I d x ^ i * cls I d y ^ (D - i) := by
  have hterm : ∀ i ∈ Finset.range (D + 1), x ^ i * y ^ (D - i) ∈ I ^ (d * D) ∧ d * i + d * (D - i) = d * D := by
    intro i hi
    have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdeg : d * i + d * (D - i) = d * D := by rw [← mul_add, Nat.add_sub_cancel' hi']
    refine ⟨?_, hdeg⟩
    rw [← hdeg, pow_add]
    exact Ideal.mul_mem_mul (pow_mem_pow_mul hx i) (pow_mem_pow_mul hy (D - i))
  rw [cls_sum _ _ fun i hi => by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (hterm i hi).1]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_assoc, cls_smul _ (hterm i hi).1, mul_assoc, cls_pow hx, cls_pow hy,
    cls_mul (pow_mem_pow_mul hx i) (pow_mem_pow_mul hy _), (hterm i hi).2]
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens

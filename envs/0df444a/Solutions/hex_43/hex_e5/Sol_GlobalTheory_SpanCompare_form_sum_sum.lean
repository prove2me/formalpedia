-- Prove2me | solution 1 for GlobalTheory.SpanCompare.form_sum_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:42.747353+00:00
-- url     : https://prove2.me/submissions/1fd06c77-f1f3-4d12-81f2-503b35eb4520

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDecompositionComparison
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix ComplexConjugate
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SpanCompare
namespace GlobalTheory.SpanCompare
theorem _root_.solution {n ι : Type*} [Fintype n] (H : Matrix n n ℂ) (s : Finset ι) (c : ι → ℂ)
    (v : ι → n → ℂ) :
    HermFrame.form H (∑ i ∈ s, c i • v i) (∑ j ∈ s, c j • v j) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * HermFrame.form H (v i) (v j) := by
  simp only [HermFrame.form, star_sum, mulVec_sum, sum_dotProduct, dotProduct_sum, star_smul,
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def]
  ring
end GlobalTheory.SpanCompare

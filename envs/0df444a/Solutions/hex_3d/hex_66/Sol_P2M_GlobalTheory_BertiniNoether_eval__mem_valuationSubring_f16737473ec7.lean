-- Prove2me | solution 1 for P2M_GlobalTheory_BertiniNoether_eval__mem_valuationSubring_f16737473ec7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:22:49.545465+00:00
-- url     : https://prove2.me/submissions/14f4d414-ee48-44c1-b747-dbff7e2243eb

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_1b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringLeOfResidueIndependent
import Theorems.hex_c0.hex_8b.Thm_GlobalTheory_BertiniNoether_aeval_mem_valuationSubring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.BertiniNoether
namespace GlobalTheory.BertiniNoether
theorem _root_.solution {F : Type} [Field F] {L : Type} [Field L] [Algebra F L] {t ω : L}
    {V : ValuationSubring F} {W : ValuationSubring L} (h : ∀ a : F, algebraMap F L a ∈ W ↔ a ∈ V)
    (ht : t ∈ W) (hω : ω ∈ W) (R : Polynomial (Polynomial F)) (hR : ∀ i j, (R.coeff i).coeff j ∈ V) :
    R.eval₂ (Polynomial.aeval t).toRingHom ω ∈ W := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (aeval_mem_valuationSubring h ht _ (hR i)) (pow_mem hω i)
end GlobalTheory.BertiniNoether

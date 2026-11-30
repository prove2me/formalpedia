-- Prove2me | solution 1 for GlobalTheory.FinRingNorm.exists_sq_sub_mul_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:20.423634+00:00
-- url     : https://prove2.me/submissions/39629894-b438-4763-b7b4-46d1038baf3f

import Mathlib
import Definitions.hex_61.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntRing
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingNormFormSurjective
import Theorems.hex_d6.hex_8d.Thm_GlobalTheory_FinRingNorm_finiteRing_sq_sub_mul_sq_eq_of_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain GlobalTheory.TauNorm Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.FinRingNorm
namespace GlobalTheory.FinRingNorm
theorem _root_.solution : ∀ (S : Type) [CommRing S] [Finite S], IsUnit (2 : S) →
    ∀ d s : S, IsUnit d → IsUnit s → ∃ a b : S, a ^ 2 - d * b ^ 2 = s :=
  fun S _ _ h2 d s hd hs => finiteRing_sq_sub_mul_sq_eq_of_card _ S rfl h2 d s hd hs
end GlobalTheory.FinRingNorm

-- Prove2me | solution 1 for GlobalTheory.T.exists_algebra_norm_eq_of_isFirstChernClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:02:57.076261+00:00
-- url     : https://prove2.me/submissions/04598796-d2be-42e5-92ef-bf120cbbed84

import Mathlib
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FieldNormSurjective
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_02.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FieldNormSurjectiveStatement
import Theorems.hex_49.hex_4d.Thm_GlobalTheory_norm_surjective_of_is_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L], IsFirstChernClassOfLineBundle K →
  ∀ b : K, b ≠ 0 → ∃ x : L, Algebra.norm K x = b := by
  first | exact @GlobalTheory.norm_surjective_of_is_c1 | exact GlobalTheory.norm_surjective_of_is_c1 | (intros; apply GlobalTheory.norm_surjective_of_is_c1 <;> assumption)
end _root_.GlobalTheory.T

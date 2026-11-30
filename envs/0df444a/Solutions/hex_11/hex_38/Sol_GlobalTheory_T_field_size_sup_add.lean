-- Prove2me | solution 1 for GlobalTheory.T.field_size_sup_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:17:57.717771+00:00
-- url     : https://prove2.me/submissions/764f7260-9149-4e1e-aa0e-a0394ab06c9a

import Mathlib
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAdd
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_d4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAddStatement
import Theorems.hex_af.hex_bc.Thm_GlobalTheory_FieldSize_sz_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F F' : IntermediateField ℚ ℂ) (a b a' b' : ℝ), Sz F a b → Sz F' a' b' → Sz (F ⊔ F') (a + a') (b + b') := by
  first | exact @GlobalTheory.FieldSize.sz_sup | exact GlobalTheory.FieldSize.sz_sup | (intros; apply GlobalTheory.FieldSize.sz_sup <;> assumption)
end _root_.GlobalTheory.T

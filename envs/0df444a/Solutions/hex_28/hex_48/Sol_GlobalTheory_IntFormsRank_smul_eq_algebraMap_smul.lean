-- Prove2me | solution 1 for GlobalTheory.IntFormsRank.smul_eq_algebraMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T14:25:37.517382+00:00
-- url     : https://prove2.me/submissions/6f0443ef-45b5-4e23-9d78-dd5b2da26a5b

import Mathlib
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexificationBaseChangeLinearOneTmul
import Definitions.hex_be.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroSmulMemSpan
import Definitions.hex_77.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFormsSpanInvariant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IntFormsRank
variable {LL : Type} [Field LL] [NumberField LL] {n : ℕ}
theorem _root_.solution (r : 𝓞 LL) (z : Fin n → LL) : r • z = (algebraMap (𝓞 LL) LL r) • z := by
  exact (algebraMap_smul LL r z).symm

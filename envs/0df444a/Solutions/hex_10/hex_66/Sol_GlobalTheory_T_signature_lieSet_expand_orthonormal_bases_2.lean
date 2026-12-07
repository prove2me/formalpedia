-- Prove2me | solution 2 for GlobalTheory.T.signature_lieSet_expand_orthonormal_bases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:32.06404+00:00
-- url     : https://prove2.me/submissions/9525fb37-42b5-4ea3-aa86-0c9cd5260064

import Mathlib
import Definitions.hex_d4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignatureLieSetExpandOrthonormalBases
import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignatureLieSetExpandOrthonormalBasesStatement
import Theorems.hex_59.hex_13.Thm_GlobalTheory_TypeSum_CasBasis_lieSet_expand_bases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool), ∀ U ∈ lieSet ε, U = ∑ b, (trace (U * pB ε b)).re • pB ε b - ∑ i, (trace (U * kB ε i)).re • kB ε i := by
  first | exact @GlobalTheory.TypeSum.CasBasis.lieSet_expand_bases | exact GlobalTheory.TypeSum.CasBasis.lieSet_expand_bases | (intros; apply GlobalTheory.TypeSum.CasBasis.lieSet_expand_bases <;> assumption)
end _root_.GlobalTheory.T

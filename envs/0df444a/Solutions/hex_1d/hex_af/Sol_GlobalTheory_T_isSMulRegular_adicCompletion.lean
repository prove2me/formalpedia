-- Prove2me | solution 1 for GlobalTheory.T.isSMulRegular_adicCompletion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:58:09.875792+00:00
-- url     : https://prove2.me/submissions/5f30e000-6f16-4490-91f7-2f019ab77d71

import Mathlib
import Definitions.hex_bf.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularAdicCompletion
import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_a0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularAdicCompletionStatement
import Theorems.hex_a6.hex_53.Thm_GlobalTheory_isSMulRegular_natCast_adicCompletion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (A : Type) [CommRing A], IsSMulRegular A (p : A) → IsSMulRegular (AdicCompletion (Ideal.span {(p : A)}) A) (p : AdicCompletion (Ideal.span {(p : A)}) A) := by
  first | exact @GlobalTheory.isSMulRegular_natCast_adicCompletion | exact GlobalTheory.isSMulRegular_natCast_adicCompletion | (intros; apply GlobalTheory.isSMulRegular_natCast_adicCompletion <;> assumption)
end _root_.GlobalTheory.T

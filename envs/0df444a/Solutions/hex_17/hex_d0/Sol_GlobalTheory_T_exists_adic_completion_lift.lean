-- Prove2me | solution 1 for GlobalTheory.T.exists_adic_completion_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:24:41.23982+00:00
-- url     : https://prove2.me/submissions/cd293ead-f8dc-4cc1-a42a-80f098adb9f3

import Mathlib
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdicCompletionLift
import Mathlib
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdicCompletionLiftStatement
import Theorems.hex_26.hex_86.Thm_GlobalTheory_exists_maximalIdeal_adicCompletion_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A R : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] (φ : A →+* R), IsAdicComplete (maximalIdeal R) R → (maximalIdeal A).map φ = maximalIdeal R → ∃ ψ : AdicCompletion (maximalIdeal A) A →+* R, ψ.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) = φ := by
  first | exact @GlobalTheory.exists_maximalIdeal_adicCompletion_lift | exact GlobalTheory.exists_maximalIdeal_adicCompletion_lift | (intros; apply GlobalTheory.exists_maximalIdeal_adicCompletion_lift <;> assumption)
end _root_.GlobalTheory.T

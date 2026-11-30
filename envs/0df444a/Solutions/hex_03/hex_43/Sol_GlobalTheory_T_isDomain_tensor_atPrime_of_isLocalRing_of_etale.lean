-- Prove2me | solution 1 for GlobalTheory.T.isDomain_tensor_atPrime_of_isLocalRing_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:48:49.768025+00:00
-- url     : https://prove2.me/submissions/eab4a0cc-0b16-4aa8-a72a-035a9b47d623

import Mathlib
import Definitions.hex_fb.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLocalizationAtPrimeIsDomainOfIsLocalRingEt
import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_18.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLocalizationAtPrimeIsDomainOfIsLocalRingEtStatement
import Theorems.hex_af.hex_d3.Thm_GlobalTheory_tensor_localization_atPrime_isDomain_of_isLocalRing_etale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P R E : Type) [CommRing P] [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra P R] [CommRing E] [Algebra P E] [Algebra.Etale P E] (Q : Ideal E) [Q.IsPrime],
    IsLocalRing (TensorProduct P R (Localization.AtPrime Q)) → IsDomain (TensorProduct P R (Localization.AtPrime Q)) := by
  first | (exact @GlobalTheory.tensor_localization_atPrime_isDomain_of_isLocalRing_etale) | (exact GlobalTheory.tensor_localization_atPrime_isDomain_of_isLocalRing_etale) | (intros; apply GlobalTheory.tensor_localization_atPrime_isDomain_of_isLocalRing_etale <;> assumption)
end _root_.GlobalTheory.T

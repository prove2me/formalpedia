-- Prove2me | solution 1 for GlobalTheory.T.isAlgClosed_fractionRing_of_monic_polynomials_have_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:41:11.434916+00:00
-- url     : https://prove2.me/submissions/54a1b586-0011-4d2d-864f-6c454770f913

import Mathlib
import Definitions.hex_53.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingOfMonicPolynomialsHaveRoo
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_63.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingOfMonicPolynomialsHaveRooStatement
import Theorems.hex_51.hex_be.Thm_GlobalTheory_isAlgClosed_fractionRing_of_AIC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A], AIC A → IsAlgClosed (FractionRing A) := by
  first | (exact @GlobalTheory.isAlgClosed_fractionRing_of_AIC) | (exact GlobalTheory.isAlgClosed_fractionRing_of_AIC) | (intros; apply GlobalTheory.isAlgClosed_fractionRing_of_AIC  <;> assumption)
end _root_.GlobalTheory.T

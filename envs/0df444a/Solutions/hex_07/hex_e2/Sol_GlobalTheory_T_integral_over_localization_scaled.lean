-- Prove2me | solution 1 for GlobalTheory.T.integral_over_localization_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:57:11.933896+00:00
-- url     : https://prove2.me/submissions/0677f1b7-055f-4f34-b4fb-24ff9b84db84

import Mathlib
import Definitions.hex_14.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralOverLocalizationScaled
import Mathlib
import Definitions.hex_a5.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralOverLocalizationScaledStatement
import Theorems.hex_5a.hex_f8.Thm_GlobalTheory_CompanionTheory_Ggeo_ClearDenominators_exists_mul_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {o K : Type} [CommRing o] [Field K] [Algebra o K] (A : Subalgebra o K) (R : Subring K), (∀ a ∈ A, a ∈ R) → (∀ r ∈ R, ∃ u ∈ A, ∃ v ∈ A, v ≠ 0 ∧ v⁻¹ ∈ R ∧ r = u / v) → ∀ (t : K), IsIntegral R t → ∃ v ∈ A, v ≠ 0 ∧ v⁻¹ ∈ R ∧ IsIntegral A (v * t) := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.ClearDenominators.exists_mul_isIntegral | exact GlobalTheory.CompanionTheory.Ggeo.ClearDenominators.exists_mul_isIntegral | (intros; apply GlobalTheory.CompanionTheory.Ggeo.ClearDenominators.exists_mul_isIntegral <;> assumption)
end _root_.GlobalTheory.T

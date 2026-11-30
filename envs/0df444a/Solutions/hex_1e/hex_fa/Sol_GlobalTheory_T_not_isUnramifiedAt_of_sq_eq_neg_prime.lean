-- Prove2me | solution 1 for GlobalTheory.T.not_isUnramifiedAt_of_sq_eq_neg_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:37:08.835145+00:00
-- url     : https://prove2.me/submissions/baef7af4-ee9b-45a3-90cf-7e81d7c7167f

import Mathlib
import Definitions.hex_88.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotIsUnramifiedAtOfSqEqNegPrime
import Mathlib
import Definitions.hex_91.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotSqMulUnit
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotIsUnramifiedAtOfSqEqNegPrimeStatement
import Theorems.hex_f6.hex_9e.Thm_GlobalTheory_SqrtNegRam_not_isUnramifiedAt_of_sq_eq_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ discr E → ∀ δ : K, δ ^ 2 = -(p : K) → ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → ¬ Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal := by
  first | exact @GlobalTheory.SqrtNegRam.not_isUnramifiedAt_of_sq_eq_neg | exact GlobalTheory.SqrtNegRam.not_isUnramifiedAt_of_sq_eq_neg | (intros; apply GlobalTheory.SqrtNegRam.not_isUnramifiedAt_of_sq_eq_neg <;> assumption)
end _root_.GlobalTheory.T

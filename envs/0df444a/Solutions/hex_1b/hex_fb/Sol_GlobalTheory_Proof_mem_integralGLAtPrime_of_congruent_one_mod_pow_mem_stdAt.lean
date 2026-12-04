-- Prove2me | solution 1 for GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.mem_stdAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:06:55.410749+00:00
-- url     : https://prove2.me/submissions/ccaa5ff8-5061-4e6b-a519-ca63f525cb4b

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralPowerExpansion
import Definitions.hex_43.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLAtPrimeOfCongruentOneModPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow
theorem _root_.solution {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (x : Sp E n) :
    x ∈ stdAt E n P ↔ ∀ i, IntAt P (x i) := by
  letI : StarRing E := starRingOfComm
  exact mem_localization_standardLattice P x
end GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow

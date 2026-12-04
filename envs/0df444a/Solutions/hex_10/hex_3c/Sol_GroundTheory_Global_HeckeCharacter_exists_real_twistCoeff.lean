-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.exists_real_twistCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:18:45.492576+00:00
-- url     : https://prove2.me/submissions/a8839890-aad5-4a81-be3e-ef1d4244d6d9

import Mathlib
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_55.hex_a8.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingDivisorSum
import Definitions.hex_1d.hex_20.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
import Theorems.hex_48.hex_cd.Thm_GroundTheory_Global_HeckeCharacter_twistCoeff_mul
import Theorems.hex_b8.hex_6d.Thm_GroundTheory_Global_HeckeCharacter_twistCoeff_top
import Theorems.hex_ea.hex_a5.Thm_GroundTheory_Global_HeckeCharacter_twistCoeff_bot
import Theorems.hex_0d.hex_12.Thm_GroundTheory_Global_HeckeCharacter_twistCoeff_asIdeal_of_not_dvd
import Theorems.hex_67.hex_00.Thm_GroundTheory_Global_HeckeCharacter_coeff_asIdeal_of_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology
  Filter Ideal
open scoped ComplexOrder
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (t : ℝ)
    (hsq : ∀ x : IdeleGroup K,
      ((χ.toIdele x : ℂ) * ((ideleModule K x : ℝ) : ℂ) ^ ((t : ℂ) * I)) ^ 2 = 1)
    (J : Ideal (𝓞 K)) : ∃ r : ℝ, χ.twistCoeff t J = r := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact ⟨0, by rw [Ideal.zero_eq_bot, twistCoeff_bot, ofReal_zero]⟩
  | h₂ x hx => exact ⟨1, by rw [Ideal.isUnit_iff.1 hx, twistCoeff_top, ofReal_one]⟩
  | h₃ a p _ hp ih =>
    obtain ⟨r, hr⟩ := ih
    rw [twistCoeff_mul, hr]
    let v : HeightOneSpectrum (𝓞 K) := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have hvp : v.asIdeal = p := rfl
    by_cases hv : v.asIdeal ∣ χ.conductor
    · refine ⟨0, ?_⟩
      rw [← hvp, twistCoeff, χ.coeff_asIdeal_of_dvd hv, zero_mul, zero_mul, ofReal_zero]
    · obtain ⟨π, hπ⟩ := exists_uniformizer v
      have h := hsq (finiteEmbedding v π)
      rw [← χ.twistCoeff_asIdeal_of_not_dvd t hv hπ, hvp, sq, mul_self_eq_one_iff] at h
      rcases h with h | h
      · exact ⟨r, by rw [h, one_mul]⟩
      · exact ⟨-r, by rw [h, ofReal_neg, neg_one_mul]⟩
end GroundTheory.Global.HeckeCharacter

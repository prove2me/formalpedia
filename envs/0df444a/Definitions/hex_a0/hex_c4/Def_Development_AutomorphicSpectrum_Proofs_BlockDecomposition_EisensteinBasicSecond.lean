-- Prove2me | Definitions.hex_a0.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicSecond
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicSecond
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:25.258261+00:00
-- url     : https://prove2.me/theorems/a0c43589-7797-5393-afb2-7e7fc217bf20
-- title:
--   Eisenstein Basic Second
-- statement:
--   Definitions and structural lemmas for Eisenstein Basic Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicSecond.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar


set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField Ad3
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar partialLFunction)
noncomputable section
namespace GlobalTheory.CompanionTheory.RankinEuler
open Classical in

def partialTerm (c : HeckeCharacter ℚ) (S : Finset Pl) (s : ℂ) : Ideal (𝓞 ℚ) →* ℂ where
  toFun I := if ∀ v ∈ S, ¬ v.asIdeal ∣ I then c.coeffTerm s I else 0
  map_one' := by
    have h : ∀ v ∈ S, ¬ v.asIdeal ∣ (1 : Ideal (𝓞 ℚ)) := fun v _ hv =>
      v.isPrime.ne_top (Ideal.isUnit_iff.1 (isUnit_of_dvd_one hv))
    rw [if_pos h, map_one]
  map_mul' I J := by
    have hp : ∀ v : Pl, v.asIdeal ∣ I * J ↔ v.asIdeal ∣ I ∨ v.asIdeal ∣ J := fun v =>
      (Ideal.prime_of_isPrime v.ne_bot v.isPrime).dvd_mul
    by_cases hI : ∀ v ∈ S, ¬ v.asIdeal ∣ I
    · by_cases hJ : ∀ v ∈ S, ¬ v.asIdeal ∣ J
      · have hIJ : ∀ v ∈ S, ¬ v.asIdeal ∣ I * J := fun v hv h =>
          ((hp v).1 h).elim (hI v hv) (hJ v hv)
        rw [if_pos hIJ, if_pos hI, if_pos hJ, map_mul]
      · have hIJ : ¬ ∀ v ∈ S, ¬ v.asIdeal ∣ I * J := fun h =>
          hJ fun v hv hd => h v hv ((hp v).2 (Or.inr hd))
        rw [if_neg hIJ, if_neg hJ, mul_zero]
    · have hIJ : ¬ ∀ v ∈ S, ¬ v.asIdeal ∣ I * J := fun h =>
        hI fun v hv hd => h v hv ((hp v).2 (Or.inl hd))
      rw [if_neg hIJ, if_neg hI, zero_mul]
end GlobalTheory.CompanionTheory.RankinEuler
end



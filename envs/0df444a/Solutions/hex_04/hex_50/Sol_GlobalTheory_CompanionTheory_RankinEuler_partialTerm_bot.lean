-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinEuler.partialTerm_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:04:58.72604+00:00
-- url     : https://prove2.me/submissions/aa684d09-0d50-45b0-a2a9-819ca75740f3

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicSecond
import Theorems.hex_8a.hex_b6.Thm_GlobalTheory_CompanionTheory_RankinEuler_norm_partialTerm_le
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot



set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField Ad3
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar partialLFunction)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinEuler
namespace GlobalTheory.CompanionTheory.RankinEuler
theorem _root_.solution (c : HeckeCharacter ℚ) (S : Finset Pl) (s : ℂ) :
    partialTerm c S s ⊥ = 0 := by
  have h := norm_partialTerm_le c S s ⊥
  rw [c.coeffTerm_bot, norm_zero] at h
  exact norm_le_zero_iff.1 h
end GlobalTheory.CompanionTheory.RankinEuler

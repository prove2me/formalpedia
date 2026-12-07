-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinEuler.e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:08.503598+00:00
-- url     : https://prove2.me/submissions/cf67a313-f943-415b-8e22-d689e20c6ee8

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicSecond
import Theorems.hex_23.hex_11.Thm_GlobalTheory_CompanionTheory_RankinEuler_hasProd_partial
import Theorems.hex_12.hex_1d.Thm_GlobalTheory_CompanionTheory_RankinEuler_multipliable_local
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_37.hex_4c.Thm_GroundTheory_Global_HeckeCharacter_isUnramifiedChar_localChar_iff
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinEuler
namespace GlobalTheory.CompanionTheory.RankinEuler
theorem _root_.solution (_ : Ad3.R.B0) : Ad3.R.E2 := by
  intro S s hs
  refine ⟨fun c hc => ⟨fun v hv => ?_, hasProd_partial c S hs hc⟩,
    fun ν hν => multipliable_local S hs ν hν⟩
  by_contra hvS
  exact (c.isUnramifiedChar_localChar_iff v).1 (hc v hvS) hv
end GlobalTheory.CompanionTheory.RankinEuler

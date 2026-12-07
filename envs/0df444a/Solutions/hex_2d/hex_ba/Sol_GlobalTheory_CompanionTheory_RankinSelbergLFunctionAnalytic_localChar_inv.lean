-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.localChar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:38.402295+00:00
-- url     : https://prove2.me/submissions/d3f16bc5-55b8-4e78-bf23-f14816bfb010

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirst
import Definitions.hex_cb.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLFunctionAnalytic
import Theorems.hex_11.hex_34.Thm_GroundTheory_Automorphic_GodementSection_localChar_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic
namespace GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic
theorem _root_.solution (c : HeckeCharacter ℚ) (v : Pl) : localChar c⁻¹ v = (localChar c v)⁻¹ := by
  have h := GroundTheory.Automorphic.GodementSection.localChar_mul_inv (1 : HeckeCharacter ℚ) c v
  have h1 : localChar (1 : HeckeCharacter ℚ) v = 1 := by
    have h2 := GroundTheory.Automorphic.GodementSection.localChar_mul_inv c c v
    rwa [mul_inv_cancel, mul_inv_cancel] at h2
  rw [one_mul, h1, one_mul] at h
  exact h
end GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic

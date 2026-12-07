-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.Fn_cinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:01.613544+00:00
-- url     : https://prove2.me/submissions/53d321d4-ae7a-431c-9e95-1db8c0f4c2f4

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform
import Theorems.hex_7b.hex_b2.Thm_GlobalTheory_CompanionTheory_RankinSelbergHeckeProjection_toIdele_sq
import Theorems.hex_30.hex_50.Thm_GlobalTheory_CompanionTheory_RankinSelbergHeckeProjection_Fn_scal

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
variable {φ : G2 → ℂ} {ω c : HeckeCharacter ℚ}
namespace GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
theorem _root_.solution (hcen : ∀ (z : Jd) g, φ (dg2 z z * g) = (ω.toIdele z : ℂ) * φ g) (hc2 : c * c = 1) (u u' : G2) :
    CInv (Fn φ c u u') := fun z g => by
  rw [Fn_scal hcen, toIdele_sq hc2, one_mul]
end GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection

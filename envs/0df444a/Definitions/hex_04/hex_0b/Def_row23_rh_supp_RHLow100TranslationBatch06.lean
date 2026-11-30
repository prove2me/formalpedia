-- Prove2me | Definitions.hex_04.hex_0b.Def_row23_rh_supp_RHLow100TranslationBatch06
-- name    : row23_rh_supp_RHLow100TranslationBatch06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:52:19.1919+00:00
-- url     : https://prove2.me/theorems/040b84d1-ff30-48e5-a53d-8d55cce2a3d4
-- title:
--   Row 23 RH support: RHLow100TranslationBatch06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_5f.hex_ae.Def_TaoFivePrimes_RH14To100TranslationInterface
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace RHLow100Translation
theorem row48 : CertifiedLiteralTranslation.checkRecord ⟨48, by decide⟩
    (CertifiedLiteralTranslation.recordAt ⟨48, by decide⟩) = true := by
  decide +kernel
theorem row49 : CertifiedLiteralTranslation.checkRecord ⟨49, by decide⟩
    (CertifiedLiteralTranslation.recordAt ⟨49, by decide⟩) = true := by
  decide +kernel
theorem row50 : CertifiedLiteralTranslation.checkRecord ⟨50, by decide⟩
    (CertifiedLiteralTranslation.recordAt ⟨50, by decide⟩) = true := by
  decide +kernel
theorem row51 : CertifiedLiteralTranslation.checkRecord ⟨51, by decide⟩
    (CertifiedLiteralTranslation.recordAt ⟨51, by decide⟩) = true := by
  decide +kernel
theorem row52 : CertifiedLiteralTranslation.checkRecord ⟨52, by decide⟩
    (CertifiedLiteralTranslation.recordAt ⟨52, by decide⟩) = true := by
  decide +kernel
theorem row53 : CertifiedLiteralTranslation.checkRecord ⟨53, by decide⟩
    (CertifiedLiteralTranslation.recordAt ⟨53, by decide⟩) = true := by
  decide +kernel
theorem row54 : CertifiedLiteralTranslation.checkRecord ⟨54, by decide⟩
    (CertifiedLiteralTranslation.recordAt ⟨54, by decide⟩) = true := by
  decide +kernel
theorem row55 : CertifiedLiteralTranslation.checkRecord ⟨55, by decide⟩
    (CertifiedLiteralTranslation.recordAt ⟨55, by decide⟩) = true := by
  decide +kernel
end RHLow100Translation
#print axioms RHLow100Translation.row48
#print axioms RHLow100Translation.row49
#print axioms RHLow100Translation.row50
#print axioms RHLow100Translation.row51
#print axioms RHLow100Translation.row52
#print axioms RHLow100Translation.row53
#print axioms RHLow100Translation.row54
#print axioms RHLow100Translation.row55



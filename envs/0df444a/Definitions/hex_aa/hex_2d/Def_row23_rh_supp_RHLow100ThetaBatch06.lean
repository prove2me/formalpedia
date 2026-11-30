-- Prove2me | Definitions.hex_aa.hex_2d.Def_row23_rh_supp_RHLow100ThetaBatch06
-- name    : row23_rh_supp_RHLow100ThetaBatch06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:51:08.775633+00:00
-- url     : https://prove2.me/theorems/aa2de321-20a9-413b-9d3b-7cb4a12e1040
-- title:
--   Row 23 RH support: RHLow100ThetaBatch06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_87.hex_fa.Def_TaoFivePrimes_RH14To100ThetaInterface
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace RHLow100Theta
theorem row06point0 (ha : CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨0, by decide⟩) :
    CertifiedJetRecords.checkRecord ⟨6, by decide⟩ ⟨0, by decide⟩
      (CertifiedJetRecords.recordAt ⟨6, by decide⟩ ⟨0, by decide⟩) = true := by
  decide +kernel
theorem row06point1 (ha : CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨1, by decide⟩) :
    CertifiedJetRecords.checkRecord ⟨6, by decide⟩ ⟨1, by decide⟩
      (CertifiedJetRecords.recordAt ⟨6, by decide⟩ ⟨1, by decide⟩) = true := by
  decide +kernel
theorem row06point2 (ha : CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨2, by decide⟩) :
    CertifiedJetRecords.checkRecord ⟨6, by decide⟩ ⟨2, by decide⟩
      (CertifiedJetRecords.recordAt ⟨6, by decide⟩ ⟨2, by decide⟩) = true := by
  decide +kernel
theorem row06point3 (ha : CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨3, by decide⟩) :
    CertifiedJetRecords.checkRecord ⟨6, by decide⟩ ⟨3, by decide⟩
      (CertifiedJetRecords.recordAt ⟨6, by decide⟩ ⟨3, by decide⟩) = true := by
  decide +kernel
theorem row06point4 (ha : CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨4, by decide⟩) :
    CertifiedJetRecords.checkRecord ⟨6, by decide⟩ ⟨4, by decide⟩
      (CertifiedJetRecords.recordAt ⟨6, by decide⟩ ⟨4, by decide⟩) = true := by
  have hn : ¬ CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨4, by decide⟩ := by
    unfold CertifiedThetaPoints.active
    decide +kernel
  exact False.elim (hn ha)
theorem row06point5 (ha : CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨5, by decide⟩) :
    CertifiedJetRecords.checkRecord ⟨6, by decide⟩ ⟨5, by decide⟩
      (CertifiedJetRecords.recordAt ⟨6, by decide⟩ ⟨5, by decide⟩) = true := by
  have hn : ¬ CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨5, by decide⟩ := by
    unfold CertifiedThetaPoints.active
    decide +kernel
  exact False.elim (hn ha)
theorem row06point6 (ha : CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨6, by decide⟩) :
    CertifiedJetRecords.checkRecord ⟨6, by decide⟩ ⟨6, by decide⟩
      (CertifiedJetRecords.recordAt ⟨6, by decide⟩ ⟨6, by decide⟩) = true := by
  have hn : ¬ CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨6, by decide⟩ := by
    unfold CertifiedThetaPoints.active
    decide +kernel
  exact False.elim (hn ha)
theorem row06point7 (ha : CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨7, by decide⟩) :
    CertifiedJetRecords.checkRecord ⟨6, by decide⟩ ⟨7, by decide⟩
      (CertifiedJetRecords.recordAt ⟨6, by decide⟩ ⟨7, by decide⟩) = true := by
  have hn : ¬ CertifiedThetaPoints.active ⟨6, by decide⟩ ⟨7, by decide⟩ := by
    unfold CertifiedThetaPoints.active
    decide +kernel
  exact False.elim (hn ha)
end RHLow100Theta
#print axioms RHLow100Theta.row06point0
#print axioms RHLow100Theta.row06point1
#print axioms RHLow100Theta.row06point2
#print axioms RHLow100Theta.row06point3
#print axioms RHLow100Theta.row06point4
#print axioms RHLow100Theta.row06point5
#print axioms RHLow100Theta.row06point6
#print axioms RHLow100Theta.row06point7



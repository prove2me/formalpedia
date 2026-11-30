-- Prove2me | Definitions.hex_d8.hex_b8.Def_CK_GeneralCK_Certificates_E8TAxisProd0201Certified__20_q14_q00
-- name    : CK_GeneralCK_Certificates_E8TAxisProd0201Certified__20_q14_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T00:06:38.495192+00:00
-- url     : https://prove2.me/theorems/d8b85ff9-b315-4e6b-b2ff-740fd22156b1
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisProd0201Certified (+19 modules: GeneralCK.Certificates.E8TAxisProd0202Certified, GeneralCK.Certificates.E8TAxisProd0203Certified…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisProd0201Certified (+19 modules: GeneralCK.Certificates.E8TAxisProd0202Certified, GeneralCK.Certificates.E8TAxisProd0203Certified, GeneralCK.Certificates.E8TAxisProd0204Certified, GeneralCK.Certificates.E8TAxisProd0205Certified, GeneralCK.Certificates.E8TAxisProd0206Certified, GeneralCK.Certificates.E8TAxisProd0207Certified, GeneralCK.Certificates.E8TAxisProd0208Certified, GeneralCK.Certificates.E8TAxisProd0209Certified, GeneralCK.Certificates.E8TAxisProd0210Certified, GeneralCK.Certificates.E8TAxisProd0211Certified, GeneralCK.Certificates.E8TAxisProd0212Certified, GeneralCK.Certificates.E8TAxisProd0213Certified, GeneralCK.Certificates.E8TAxisProd0214Certified, GeneralCK.Certificates.E8TAxisProd0215Certified, GeneralCK.Certificates.E8TAxisProd0216Certified, GeneralCK.Certificates.E8TAxisProd0217Certified, GeneralCK.Certificates.E8TAxisProd0218Certified, GeneralCK.Certificates.E8TAxisProd0219Certified, GeneralCK.Certificates.E8TAxisProd0220Certified) (piece 15 of 20) (piece 1 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisProd0201Certified (+19 modules: GeneralCK.Certificates.E8TAxisProd0202Certified, GeneralCK.Certificates.E8TAxisProd0203Certified, GeneralCK.Certificates.E8TAxisProd0204Certified, GeneralCK.Certificates.E8TAxisProd0205Certified, GeneralCK.Certificates.E8TAxisProd0206Certified, GeneralCK.Certificates.E8TAxisProd0207Certified, GeneralCK.Certificates.E8TAxisProd0208Certified, GeneralCK.Certificates.E8TAxisProd0209Certified, GeneralCK.Certificates.E8TAxisProd0210Certified, GeneralCK.Certificates.E8TAxisProd0211Certified, GeneralCK.Certificates.E8TAxisProd0212Certified, GeneralCK.Certificates.E8TAxisProd0213Certified, GeneralCK.Certificates.E8TAxisProd0214Certified, GeneralCK.Certificates.E8TAxisProd0215Certified, GeneralCK.Certificates.E8TAxisProd0216Certified, GeneralCK.Certificates.E8TAxisProd0217Certified, GeneralCK.Certificates.E8TAxisProd0218Certified, GeneralCK.Certificates.E8TAxisProd0219Certified, GeneralCK.Certificates.E8TAxisProd0220Certified) (piece 15 of 20) (piece 1 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisProd0201Certified (+19 modules: GeneralCK.Certificates.E8TAxisProd0202Certified, GeneralCK.Certificates.E8TAxisProd0203Certified, GeneralCK.Certificates.E8TAxisProd0204Certified, GeneralCK.Certificates.E8TAxisProd0205Certified, GeneralCK.Certificates.E8TAxisProd0206Certified, GeneralCK.Certificates.E8TAxisProd0207Certified, GeneralCK.Certificates.E8TAxisProd0208Certified, GeneralCK.Certificates.E8TAxisProd0209Certified, GeneralCK.Certificates.E8TAxisProd0210Certified, GeneralCK.Certificates.E8TAxisProd0211Certified, GeneralCK.Certificates.E8TAxisProd0212Certified, GeneralCK.Certificates.E8TAxisProd0213Certified, GeneralCK.Certificates.E8TAxisProd0214Certified, GeneralCK.Certificates.E8TAxisProd0215Certified, GeneralCK.Certificates.E8TAxisProd0216Certified, GeneralCK.Certificates.E8TAxisProd0217Certified, GeneralCK.Certificates.E8TAxisProd0218Certified, GeneralCK.Certificates.E8TAxisProd0219Certified, GeneralCK.Certificates.E8TAxisProd0220Certified) (piece 15 of 20) (piece 1 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisProd0201Certified (+19 modules: GeneralCK/Certificates/E8TAxisProd0202Certified, GeneralCK/Certificates/E8TAxisProd0203Certified, GeneralCK/Certificates/E8TAxisProd0204Certified, GeneralCK/Certificates/E8TAxisProd0205Certified, GeneralCK/Certificates/E8TAxisProd0206Certified, GeneralCK/Certificates/E8TAxisProd0207Certified, GeneralCK/Certificates/E8TAxisProd0208Certified, GeneralCK/Certificates/E8TAxisProd0209Certified, GeneralCK/Certificates/E8TAxisProd0210Certified, GeneralCK/Certificates/E8TAxisProd0211Certified, GeneralCK/Certificates/E8TAxisProd0212Certified, GeneralCK/Certificates/E8TAxisProd0213Certified, GeneralCK/Certificates/E8TAxisProd0214Certified, GeneralCK/Certificates/E8TAxisProd0215Certified, GeneralCK/Certificates/E8TAxisProd0216Certified, GeneralCK/Certificates/E8TAxisProd0217Certified, GeneralCK/Certificates/E8TAxisProd0218Certified, GeneralCK/Certificates/E8TAxisProd0219Certified, GeneralCK/Certificates/E8TAxisProd0220Certified) (piece 15 of 20) (piece 1 of 4).lean)

import Definitions.hex_b0.hex_6f.Def_CK_GeneralCK_Certificates_E8TAxisProd0201Certified__20_q13



namespace GeneralCK.Certificates.E8TAxisProd0215Certified
open GeneralCK Set E8TAxisDeltaDirectionalJet E8TAxisMixedCoefficients
open E8TAxisGeneralCenteredTaylor E8TAxisPartitionKernel
open E8TAxisProd0215Geometry E8TAxisProd0215CertifiedArithmetic

theorem centerBoxes_contains : centerBoxes.ContainsAt centerS centerT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0215EndpointWitnesses.centerA_covers
    have hh := E8TAxisProd0215GraphCenterA.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0215EndpointWitnesses.centerB_covers
    have hh := E8TAxisProd0215GraphCenterB.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0215EndpointWitnesses.centerC_covers
    have hh := E8TAxisProd0215GraphCenterC.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0215EndpointWitnesses.centerD_covers
    have hh := E8TAxisProd0215GraphCenterD.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh

end GeneralCK.Certificates.E8TAxisProd0215Certified



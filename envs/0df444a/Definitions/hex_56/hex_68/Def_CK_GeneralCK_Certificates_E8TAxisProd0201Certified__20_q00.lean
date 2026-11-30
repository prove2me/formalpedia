-- Prove2me | Definitions.hex_56.hex_68.Def_CK_GeneralCK_Certificates_E8TAxisProd0201Certified__20_q00
-- name    : CK_GeneralCK_Certificates_E8TAxisProd0201Certified__20_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T21:48:29.205973+00:00
-- url     : https://prove2.me/theorems/566844e8-06f5-49cf-b290-de7c7d4703c0
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisProd0201Certified (+19 modules: GeneralCK.Certificates.E8TAxisProd0202Certified, GeneralCK.Certificates.E8TAxisProd0203Certified…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisProd0201Certified (+19 modules: GeneralCK.Certificates.E8TAxisProd0202Certified, GeneralCK.Certificates.E8TAxisProd0203Certified, GeneralCK.Certificates.E8TAxisProd0204Certified, GeneralCK.Certificates.E8TAxisProd0205Certified, GeneralCK.Certificates.E8TAxisProd0206Certified, GeneralCK.Certificates.E8TAxisProd0207Certified, GeneralCK.Certificates.E8TAxisProd0208Certified, GeneralCK.Certificates.E8TAxisProd0209Certified, GeneralCK.Certificates.E8TAxisProd0210Certified, GeneralCK.Certificates.E8TAxisProd0211Certified, GeneralCK.Certificates.E8TAxisProd0212Certified, GeneralCK.Certificates.E8TAxisProd0213Certified, GeneralCK.Certificates.E8TAxisProd0214Certified, GeneralCK.Certificates.E8TAxisProd0215Certified, GeneralCK.Certificates.E8TAxisProd0216Certified, GeneralCK.Certificates.E8TAxisProd0217Certified, GeneralCK.Certificates.E8TAxisProd0218Certified, GeneralCK.Certificates.E8TAxisProd0219Certified, GeneralCK.Certificates.E8TAxisProd0220Certified) (piece 1 of 20)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisProd0201Certified (+19 modules: GeneralCK.Certificates.E8TAxisProd0202Certified, GeneralCK.Certificates.E8TAxisProd0203Certified, GeneralCK.Certificates.E8TAxisProd0204Certified, GeneralCK.Certificates.E8TAxisProd0205Certified, GeneralCK.Certificates.E8TAxisProd0206Certified, GeneralCK.Certificates.E8TAxisProd0207Certified, GeneralCK.Certificates.E8TAxisProd0208Certified, GeneralCK.Certificates.E8TAxisProd0209Certified, GeneralCK.Certificates.E8TAxisProd0210Certified, GeneralCK.Certificates.E8TAxisProd0211Certified, GeneralCK.Certificates.E8TAxisProd0212Certified, GeneralCK.Certificates.E8TAxisProd0213Certified, GeneralCK.Certificates.E8TAxisProd0214Certified, GeneralCK.Certificates.E8TAxisProd0215Certified, GeneralCK.Certificates.E8TAxisProd0216Certified, GeneralCK.Certificates.E8TAxisProd0217Certified, GeneralCK.Certificates.E8TAxisProd0218Certified, GeneralCK.Certificates.E8TAxisProd0219Certified, GeneralCK.Certificates.E8TAxisProd0220Certified) (piece 1 of 20)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisProd0201Certified (+19 modules: GeneralCK.Certificates.E8TAxisProd0202Certified, GeneralCK.Certificates.E8TAxisProd0203Certified, GeneralCK.Certificates.E8TAxisProd0204Certified, GeneralCK.Certificates.E8TAxisProd0205Certified, GeneralCK.Certificates.E8TAxisProd0206Certified, GeneralCK.Certificates.E8TAxisProd0207Certified, GeneralCK.Certificates.E8TAxisProd0208Certified, GeneralCK.Certificates.E8TAxisProd0209Certified, GeneralCK.Certificates.E8TAxisProd0210Certified, GeneralCK.Certificates.E8TAxisProd0211Certified, GeneralCK.Certificates.E8TAxisProd0212Certified, GeneralCK.Certificates.E8TAxisProd0213Certified, GeneralCK.Certificates.E8TAxisProd0214Certified, GeneralCK.Certificates.E8TAxisProd0215Certified, GeneralCK.Certificates.E8TAxisProd0216Certified, GeneralCK.Certificates.E8TAxisProd0217Certified, GeneralCK.Certificates.E8TAxisProd0218Certified, GeneralCK.Certificates.E8TAxisProd0219Certified, GeneralCK.Certificates.E8TAxisProd0220Certified) (piece 1 of 20) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisProd0201Certified (+19 modules: GeneralCK/Certificates/E8TAxisProd0202Certified, GeneralCK/Certificates/E8TAxisProd0203Certified, GeneralCK/Certificates/E8TAxisProd0204Certified, GeneralCK/Certificates/E8TAxisProd0205Certified, GeneralCK/Certificates/E8TAxisProd0206Certified, GeneralCK/Certificates/E8TAxisProd0207Certified, GeneralCK/Certificates/E8TAxisProd0208Certified, GeneralCK/Certificates/E8TAxisProd0209Certified, GeneralCK/Certificates/E8TAxisProd0210Certified, GeneralCK/Certificates/E8TAxisProd0211Certified, GeneralCK/Certificates/E8TAxisProd0212Certified, GeneralCK/Certificates/E8TAxisProd0213Certified, GeneralCK/Certificates/E8TAxisProd0214Certified, GeneralCK/Certificates/E8TAxisProd0215Certified, GeneralCK/Certificates/E8TAxisProd0216Certified, GeneralCK/Certificates/E8TAxisProd0217Certified, GeneralCK/Certificates/E8TAxisProd0218Certified, GeneralCK/Certificates/E8TAxisProd0219Certified, GeneralCK/Certificates/E8TAxisProd0220Certified) (piece 1 of 20).lean)

import Definitions.hex_4a.hex_29.Def_CK_GeneralCK_Certificates_E8TAxisProd0193CertifiedArithmetic__13
import Definitions.hex_cd.hex_7d.Def_CK_GeneralCK_Certificates_E8TAxisProd0201EndpointWitnesses
import Definitions.hex_ef.hex_d1.Def_CK_GeneralCK_Certificates_E8TAxisCellCertificateSchema
import Definitions.hex_00.hex_fb.Def_CK_GeneralCK_Certificates_E8TAxisProd0202EndpointWitnesses
import Definitions.hex_54.hex_fd.Def_CK_GeneralCK_Certificates_E8TAxisProd0203EndpointWitnesses
import Definitions.hex_08.hex_0a.Def_CK_GeneralCK_Certificates_E8TAxisProd0204EndpointWitnesses
import Definitions.hex_a6.hex_7d.Def_CK_GeneralCK_Certificates_E8TAxisProd0205EndpointWitnesses
import Definitions.hex_21.hex_cf.Def_CK_GeneralCK_Certificates_E8TAxisProd0206CertifiedArithmetic__6
import Definitions.hex_28.hex_a1.Def_CK_GeneralCK_Certificates_E8TAxisProd0206EndpointWitnesses
import Definitions.hex_40.hex_91.Def_CK_GeneralCK_Certificates_E8TAxisProd0207EndpointWitnesses
import Definitions.hex_19.hex_7e.Def_CK_GeneralCK_Certificates_E8TAxisProd0208EndpointWitnesses
import Definitions.hex_b2.hex_2d.Def_CK_GeneralCK_Certificates_E8TAxisProd0209EndpointWitnesses
import Definitions.hex_ea.hex_20.Def_CK_GeneralCK_Certificates_E8TAxisProd0210EndpointWitnesses
import Definitions.hex_7a.hex_1c.Def_CK_GeneralCK_Certificates_E8TAxisProd0211EndpointWitnesses
import Definitions.hex_0d.hex_89.Def_CK_GeneralCK_Certificates_E8TAxisProd0212CertifiedArithmetic__8
import Definitions.hex_44.hex_29.Def_CK_GeneralCK_Certificates_E8TAxisProd0212EndpointWitnesses
import Definitions.hex_44.hex_9b.Def_CK_GeneralCK_Certificates_E8TAxisProd0213EndpointWitnesses
import Definitions.hex_47.hex_a0.Def_CK_GeneralCK_Certificates_E8TAxisProd0214EndpointWitnesses
import Definitions.hex_3b.hex_53.Def_CK_GeneralCK_Certificates_E8TAxisProd0215EndpointWitnesses
import Definitions.hex_72.hex_60.Def_CK_GeneralCK_Certificates_E8TAxisProd0216EndpointWitnesses
import Definitions.hex_d6.hex_61.Def_CK_GeneralCK_Certificates_E8TAxisProd0217EndpointWitnesses
import Definitions.hex_cb.hex_ae.Def_CK_GeneralCK_Certificates_E8TAxisProd0218EndpointWitnesses
import Definitions.hex_ee.hex_2d.Def_CK_GeneralCK_Certificates_E8TAxisProd0219EndpointWitnesses
import Definitions.hex_af.hex_b1.Def_CK_GeneralCK_Certificates_E8TAxisProd0220CertifiedArithmetic__13
import Definitions.hex_20.hex_fd.Def_CK_GeneralCK_Certificates_E8TAxisProd0220EndpointWitnesses

-- ===== source module GeneralCK.Certificates.E8TAxisProd0201Certified =====
section

namespace GeneralCK.Certificates.E8TAxisProd0201Certified
open GeneralCK Set E8TAxisDeltaDirectionalJet E8TAxisMixedCoefficients
open E8TAxisGeneralCenteredTaylor E8TAxisPartitionKernel
open E8TAxisProd0201Geometry E8TAxisProd0201CertifiedArithmetic

theorem centerBoxes_contains : centerBoxes.ContainsAt centerS centerT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0201EndpointWitnesses.centerA_covers
    have hh := E8TAxisProd0201GraphCenterA.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0201EndpointWitnesses.centerB_covers
    have hh := E8TAxisProd0201GraphCenterB.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0201EndpointWitnesses.centerC_covers
    have hh := E8TAxisProd0201GraphCenterC.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0201EndpointWitnesses.centerD_covers
    have hh := E8TAxisProd0201GraphCenterD.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh

theorem wholeBoxes_contains {s t : ℝ} (h : InCell s t) : wholeBoxes.ContainsAt s t := by
  rcases h with ⟨hsl, hsu, htl, htu⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0201EndpointWitnesses.wholeA_covers_slope
      (s := t) ⟨htl, htu⟩
    have hh := E8TAxisProd0201GraphWholeA.qJetBox_contains ha hpos
    rwa [hy] at hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0201EndpointWitnesses.wholeB_covers_slope
      (s := 2*s+t) ⟨by linarith, by linarith⟩
    have hh := E8TAxisProd0201GraphWholeB.qJetBox_contains ha hpos
    rwa [hy] at hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0201EndpointWitnesses.wholeC_covers_slope
      (s := s+t) ⟨by linarith, by linarith⟩
    have hh := E8TAxisProd0201GraphWholeC.qJetBox_contains ha hpos
    rwa [hy] at hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0201EndpointWitnesses.wholeD_covers_slope
      (s := s) ⟨hsl, hsu⟩
    have hh := E8TAxisProd0201GraphWholeD.qJetBox_contains ha hpos
    rwa [hy] at hh

noncomputable def certificate : E8TAxisCellCertificateSchema.Certificate precision :=
  ⟨rectangle, centerS, centerT, data⟩

theorem cellPositive : CellPositive rectangle := by
  apply E8TAxisCellCertificateSchema.Certificate.cellPositive certificate
  · simpa [certificate, rectangle, Rect.Covers, InCell] using center_mem
  · intro s t h
    have hi : InCell s t := by simpa [certificate, rectangle, Rect.Covers, InCell] using h
    rcases hi with ⟨hsl, hsu, htl, htu⟩
    obtain ⟨aa, _, haa, hya⟩ := E8TAxisProd0201EndpointWitnesses.wholeA_covers_slope
      (s := t) ⟨htl, htu⟩
    obtain ⟨ab, _, hab, hyb⟩ := E8TAxisProd0201EndpointWitnesses.wholeB_covers_slope
      (s := 2*s+t) ⟨by linarith, by linarith⟩
    obtain ⟨ac, _, hac, hyc⟩ := E8TAxisProd0201EndpointWitnesses.wholeC_covers_slope
      (s := s+t) ⟨by linarith, by linarith⟩
    obtain ⟨ad, _, had, hyd⟩ := E8TAxisProd0201EndpointWitnesses.wholeD_covers_slope
      (s := s) ⟨hsl, hsu⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hya]; exact ⟨E8TAxisStableScalar.X aa, E8TAxisStableScalar.X_pos haa,
        E8TAxisStableScalar.e8Theta_X haa⟩
    · rw [← hyb]; exact ⟨E8TAxisStableScalar.X ab, E8TAxisStableScalar.X_pos hab,
        E8TAxisStableScalar.e8Theta_X hab⟩
    · rw [← hyc]; exact ⟨E8TAxisStableScalar.X ac, E8TAxisStableScalar.X_pos hac,
        E8TAxisStableScalar.e8Theta_X hac⟩
    · rw [← hyd]; exact ⟨E8TAxisStableScalar.X ad, E8TAxisStableScalar.X_pos had,
        E8TAxisStableScalar.e8Theta_X had⟩
  · intro s t h
    exact (displacement_mem (by simpa [certificate, rectangle, Rect.Covers, InCell] using h)).1
  · intro s t h
    exact (displacement_mem (by simpa [certificate, rectangle, Rect.Covers, InCell] using h)).2
  · exact centerEnclosed_of_contains centerBoxes_contains
  · intro s t h
    apply wholeEnclosed_of_contains
    apply wholeBoxes_contains
    simpa [certificate, rectangle, Rect.Covers, InCell] using h
  · exact replay_positive

#print axioms centerBoxes_contains
#print axioms wholeBoxes_contains
#print axioms cellPositive
end GeneralCK.Certificates.E8TAxisProd0201Certified

end



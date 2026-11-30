-- Prove2me | Definitions.hex_44.hex_2c.Def_CK_GeneralCK_Certificates_E8TAxisProd0658Certified__19_q00
-- name    : CK_GeneralCK_Certificates_E8TAxisProd0658Certified__19_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T20:05:22.36368+00:00
-- url     : https://prove2.me/theorems/442c4f5e-245c-43d6-9eaf-efe75b61ff35
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisProd0658Certified (+18 modules: GeneralCK.Certificates.E8TAxisProd0659Certified, GeneralCK.Certificates.E8TAxisProd0660Certified…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisProd0658Certified (+18 modules: GeneralCK.Certificates.E8TAxisProd0659Certified, GeneralCK.Certificates.E8TAxisProd0660Certified, GeneralCK.Certificates.E8TAxisProd0661Certified, GeneralCK.Certificates.E8TAxisProd0662Certified, GeneralCK.Certificates.E8TAxisProd0663Certified, GeneralCK.Certificates.E8TAxisProd0664Certified, GeneralCK.Certificates.E8TAxisProd0665Certified, GeneralCK.Certificates.E8TAxisProd0666Certified, GeneralCK.Certificates.E8TAxisProd0667Certified, GeneralCK.Certificates.E8TAxisProd0668Certified, GeneralCK.Certificates.E8TAxisProd0669Certified, GeneralCK.Certificates.E8TAxisProd0670Certified, GeneralCK.Certificates.E8TAxisProd0671Certified, GeneralCK.Certificates.E8TAxisProd0672Certified, GeneralCK.Certificates.E8TAxisProd0673Certified, GeneralCK.Certificates.E8TAxisProd0674Certified, GeneralCK.Certificates.E8TAxisProd0675Certified, GeneralCK.Certificates.E8TAxisProd0676Certified) (piece 1 of 19)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisProd0658Certified (+18 modules: GeneralCK.Certificates.E8TAxisProd0659Certified, GeneralCK.Certificates.E8TAxisProd0660Certified, GeneralCK.Certificates.E8TAxisProd0661Certified, GeneralCK.Certificates.E8TAxisProd0662Certified, GeneralCK.Certificates.E8TAxisProd0663Certified, GeneralCK.Certificates.E8TAxisProd0664Certified, GeneralCK.Certificates.E8TAxisProd0665Certified, GeneralCK.Certificates.E8TAxisProd0666Certified, GeneralCK.Certificates.E8TAxisProd0667Certified, GeneralCK.Certificates.E8TAxisProd0668Certified, GeneralCK.Certificates.E8TAxisProd0669Certified, GeneralCK.Certificates.E8TAxisProd0670Certified, GeneralCK.Certificates.E8TAxisProd0671Certified, GeneralCK.Certificates.E8TAxisProd0672Certified, GeneralCK.Certificates.E8TAxisProd0673Certified, GeneralCK.Certificates.E8TAxisProd0674Certified, GeneralCK.Certificates.E8TAxisProd0675Certified, GeneralCK.Certificates.E8TAxisProd0676Certified) (piece 1 of 19)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisProd0658Certified (+18 modules: GeneralCK.Certificates.E8TAxisProd0659Certified, GeneralCK.Certificates.E8TAxisProd0660Certified, GeneralCK.Certificates.E8TAxisProd0661Certified, GeneralCK.Certificates.E8TAxisProd0662Certified, GeneralCK.Certificates.E8TAxisProd0663Certified, GeneralCK.Certificates.E8TAxisProd0664Certified, GeneralCK.Certificates.E8TAxisProd0665Certified, GeneralCK.Certificates.E8TAxisProd0666Certified, GeneralCK.Certificates.E8TAxisProd0667Certified, GeneralCK.Certificates.E8TAxisProd0668Certified, GeneralCK.Certificates.E8TAxisProd0669Certified, GeneralCK.Certificates.E8TAxisProd0670Certified, GeneralCK.Certificates.E8TAxisProd0671Certified, GeneralCK.Certificates.E8TAxisProd0672Certified, GeneralCK.Certificates.E8TAxisProd0673Certified, GeneralCK.Certificates.E8TAxisProd0674Certified, GeneralCK.Certificates.E8TAxisProd0675Certified, GeneralCK.Certificates.E8TAxisProd0676Certified) (piece 1 of 19) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisProd0658Certified (+18 modules: GeneralCK/Certificates/E8TAxisProd0659Certified, GeneralCK/Certificates/E8TAxisProd0660Certified, GeneralCK/Certificates/E8TAxisProd0661Certified, GeneralCK/Certificates/E8TAxisProd0662Certified, GeneralCK/Certificates/E8TAxisProd0663Certified, GeneralCK/Certificates/E8TAxisProd0664Certified, GeneralCK/Certificates/E8TAxisProd0665Certified, GeneralCK/Certificates/E8TAxisProd0666Certified, GeneralCK/Certificates/E8TAxisProd0667Certified, GeneralCK/Certificates/E8TAxisProd0668Certified, GeneralCK/Certificates/E8TAxisProd0669Certified, GeneralCK/Certificates/E8TAxisProd0670Certified, GeneralCK/Certificates/E8TAxisProd0671Certified, GeneralCK/Certificates/E8TAxisProd0672Certified, GeneralCK/Certificates/E8TAxisProd0673Certified, GeneralCK/Certificates/E8TAxisProd0674Certified, GeneralCK/Certificates/E8TAxisProd0675Certified, GeneralCK/Certificates/E8TAxisProd0676Certified) (piece 1 of 19).lean)

import Definitions.hex_06.hex_1c.Def_CK_GeneralCK_Certificates_E8TAxisProd0652CertifiedArithmetic__13
import Definitions.hex_43.hex_92.Def_CK_GeneralCK_Certificates_E8TAxisProd0658EndpointWitnesses
import Definitions.hex_ef.hex_d1.Def_CK_GeneralCK_Certificates_E8TAxisCellCertificateSchema
import Definitions.hex_24.hex_a0.Def_CK_GeneralCK_Certificates_E8TAxisProd0659EndpointWitnesses
import Definitions.hex_dd.hex_2a.Def_CK_GeneralCK_Certificates_E8TAxisProd0660EndpointWitnesses
import Definitions.hex_0e.hex_b5.Def_CK_GeneralCK_Certificates_E8TAxisProd0661EndpointWitnesses
import Definitions.hex_fa.hex_e7.Def_CK_GeneralCK_Certificates_E8TAxisProd0662EndpointWitnesses
import Definitions.hex_7e.hex_16.Def_CK_GeneralCK_Certificates_E8TAxisProd0663EndpointWitnesses
import Definitions.hex_22.hex_5e.Def_CK_GeneralCK_Certificates_E8TAxisProd0664EndpointWitnesses
import Definitions.hex_95.hex_61.Def_CK_GeneralCK_Certificates_E8TAxisProd0665CertifiedArithmetic__14
import Definitions.hex_61.hex_ce.Def_CK_GeneralCK_Certificates_E8TAxisProd0665EndpointWitnesses
import Definitions.hex_2f.hex_5c.Def_CK_GeneralCK_Certificates_E8TAxisProd0666EndpointWitnesses
import Definitions.hex_ac.hex_0b.Def_CK_GeneralCK_Certificates_E8TAxisProd0667EndpointWitnesses
import Definitions.hex_f6.hex_83.Def_CK_GeneralCK_Certificates_E8TAxisProd0668EndpointWitnesses
import Definitions.hex_5c.hex_af.Def_CK_GeneralCK_Certificates_E8TAxisProd0669EndpointWitnesses
import Definitions.hex_cc.hex_f6.Def_CK_GeneralCK_Certificates_E8TAxisProd0670EndpointWitnesses
import Definitions.hex_b5.hex_48.Def_CK_GeneralCK_Certificates_E8TAxisProd0671EndpointWitnesses
import Definitions.hex_01.hex_b3.Def_CK_GeneralCK_Certificates_E8TAxisProd0672EndpointWitnesses
import Definitions.hex_19.hex_0e.Def_CK_GeneralCK_Certificates_E8TAxisProd0673EndpointWitnesses
import Definitions.hex_6e.hex_81.Def_CK_GeneralCK_Certificates_E8TAxisProd0674EndpointWitnesses
import Definitions.hex_e9.hex_eb.Def_CK_GeneralCK_Certificates_E8TAxisProd0675EndpointWitnesses
import Definitions.hex_c6.hex_62.Def_CK_GeneralCK_Certificates_E8TAxisProd0676EndpointWitnesses

-- ===== source module GeneralCK.Certificates.E8TAxisProd0658Certified =====
section

namespace GeneralCK.Certificates.E8TAxisProd0658Certified
open GeneralCK Set E8TAxisDeltaDirectionalJet E8TAxisMixedCoefficients
open E8TAxisGeneralCenteredTaylor E8TAxisPartitionKernel
open E8TAxisProd0658Geometry E8TAxisProd0658CertifiedArithmetic

theorem centerBoxes_contains : centerBoxes.ContainsAt centerS centerT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0658EndpointWitnesses.centerA_covers
    have hh := E8TAxisProd0658GraphCenterA.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0658EndpointWitnesses.centerB_covers
    have hh := E8TAxisProd0658GraphCenterB.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0658EndpointWitnesses.centerC_covers
    have hh := E8TAxisProd0658GraphCenterC.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0658EndpointWitnesses.centerD_covers
    have hh := E8TAxisProd0658GraphCenterD.qJetBox_contains ha hpos
    rw [hy] at hh
    exact hh

theorem wholeBoxes_contains {s t : ℝ} (h : InCell s t) : wholeBoxes.ContainsAt s t := by
  rcases h with ⟨hsl, hsu, htl, htu⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0658EndpointWitnesses.wholeA_covers_slope
      (s := t) ⟨htl, htu⟩
    have hh := E8TAxisProd0658GraphWholeA.qJetBox_contains ha hpos
    rwa [hy] at hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0658EndpointWitnesses.wholeB_covers_slope
      (s := 2*s+t) ⟨by linarith, by linarith⟩
    have hh := E8TAxisProd0658GraphWholeB.qJetBox_contains ha hpos
    rwa [hy] at hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0658EndpointWitnesses.wholeC_covers_slope
      (s := s+t) ⟨by linarith, by linarith⟩
    have hh := E8TAxisProd0658GraphWholeC.qJetBox_contains ha hpos
    rwa [hy] at hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0658EndpointWitnesses.wholeD_covers_slope
      (s := s) ⟨hsl, hsu⟩
    have hh := E8TAxisProd0658GraphWholeD.qJetBox_contains ha hpos
    rwa [hy] at hh

noncomputable def certificate : E8TAxisCellCertificateSchema.Certificate precision :=
  ⟨rectangle, centerS, centerT, data⟩

theorem cellPositive : CellPositive rectangle := by
  apply E8TAxisCellCertificateSchema.Certificate.cellPositive certificate
  · simpa [certificate, rectangle, Rect.Covers, InCell] using center_mem
  · intro s t h
    have hi : InCell s t := by simpa [certificate, rectangle, Rect.Covers, InCell] using h
    rcases hi with ⟨hsl, hsu, htl, htu⟩
    obtain ⟨aa, _, haa, hya⟩ := E8TAxisProd0658EndpointWitnesses.wholeA_covers_slope
      (s := t) ⟨htl, htu⟩
    obtain ⟨ab, _, hab, hyb⟩ := E8TAxisProd0658EndpointWitnesses.wholeB_covers_slope
      (s := 2*s+t) ⟨by linarith, by linarith⟩
    obtain ⟨ac, _, hac, hyc⟩ := E8TAxisProd0658EndpointWitnesses.wholeC_covers_slope
      (s := s+t) ⟨by linarith, by linarith⟩
    obtain ⟨ad, _, had, hyd⟩ := E8TAxisProd0658EndpointWitnesses.wholeD_covers_slope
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
end GeneralCK.Certificates.E8TAxisProd0658Certified

end



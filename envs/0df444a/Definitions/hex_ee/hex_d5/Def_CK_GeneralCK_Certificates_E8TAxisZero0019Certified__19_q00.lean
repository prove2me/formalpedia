-- Prove2me | Definitions.hex_ee.hex_d5.Def_CK_GeneralCK_Certificates_E8TAxisZero0019Certified__19_q00
-- name    : CK_GeneralCK_Certificates_E8TAxisZero0019Certified__19_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T01:56:57.437849+00:00
-- url     : https://prove2.me/theorems/eed5da26-df3b-4fba-bfaf-406b456b23da
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisZero0019Certified (+18 modules: GeneralCK.Certificates.E8TAxisZero0020Certified, GeneralCK.Certificates.E8TAxisZero0021Certified…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisZero0019Certified (+18 modules: GeneralCK.Certificates.E8TAxisZero0020Certified, GeneralCK.Certificates.E8TAxisZero0021Certified, GeneralCK.Certificates.E8TAxisZero0022Certified, GeneralCK.Certificates.E8TAxisZero0023Certified, GeneralCK.Certificates.E8TAxisZero0024Certified, GeneralCK.Certificates.E8TAxisZero0025Certified, GeneralCK.Certificates.E8TAxisZero0026Certified, GeneralCK.Certificates.E8TAxisZero0027Certified, GeneralCK.Certificates.E8TAxisZero0028Certified, GeneralCK.Certificates.E8TAxisZero0029Certified, GeneralCK.Certificates.E8TAxisZero0030Certified, GeneralCK.Certificates.E8TAxisZero0031Certified, GeneralCK.Certificates.E8TAxisZero0032Certified, GeneralCK.Certificates.E8TAxisZero0033Certified, GeneralCK.Certificates.E8TAxisZero0034Certified, GeneralCK.Certificates.E8TAxisZero0035Certified, GeneralCK.Certificates.E8TAxisZero0036Certified, GeneralCK.Certificates.E8TAxisZero0037Certified) (piece 1 of 19)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisZero0019Certified (+18 modules: GeneralCK.Certificates.E8TAxisZero0020Certified, GeneralCK.Certificates.E8TAxisZero0021Certified, GeneralCK.Certificates.E8TAxisZero0022Certified, GeneralCK.Certificates.E8TAxisZero0023Certified, GeneralCK.Certificates.E8TAxisZero0024Certified, GeneralCK.Certificates.E8TAxisZero0025Certified, GeneralCK.Certificates.E8TAxisZero0026Certified, GeneralCK.Certificates.E8TAxisZero0027Certified, GeneralCK.Certificates.E8TAxisZero0028Certified, GeneralCK.Certificates.E8TAxisZero0029Certified, GeneralCK.Certificates.E8TAxisZero0030Certified, GeneralCK.Certificates.E8TAxisZero0031Certified, GeneralCK.Certificates.E8TAxisZero0032Certified, GeneralCK.Certificates.E8TAxisZero0033Certified, GeneralCK.Certificates.E8TAxisZero0034Certified, GeneralCK.Certificates.E8TAxisZero0035Certified, GeneralCK.Certificates.E8TAxisZero0036Certified, GeneralCK.Certificates.E8TAxisZero0037Certified) (piece 1 of 19)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisZero0019Certified (+18 modules: GeneralCK.Certificates.E8TAxisZero0020Certified, GeneralCK.Certificates.E8TAxisZero0021Certified, GeneralCK.Certificates.E8TAxisZero0022Certified, GeneralCK.Certificates.E8TAxisZero0023Certified, GeneralCK.Certificates.E8TAxisZero0024Certified, GeneralCK.Certificates.E8TAxisZero0025Certified, GeneralCK.Certificates.E8TAxisZero0026Certified, GeneralCK.Certificates.E8TAxisZero0027Certified, GeneralCK.Certificates.E8TAxisZero0028Certified, GeneralCK.Certificates.E8TAxisZero0029Certified, GeneralCK.Certificates.E8TAxisZero0030Certified, GeneralCK.Certificates.E8TAxisZero0031Certified, GeneralCK.Certificates.E8TAxisZero0032Certified, GeneralCK.Certificates.E8TAxisZero0033Certified, GeneralCK.Certificates.E8TAxisZero0034Certified, GeneralCK.Certificates.E8TAxisZero0035Certified, GeneralCK.Certificates.E8TAxisZero0036Certified, GeneralCK.Certificates.E8TAxisZero0037Certified) (piece 1 of 19) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisZero0019Certified (+18 modules: GeneralCK/Certificates/E8TAxisZero0020Certified, GeneralCK/Certificates/E8TAxisZero0021Certified, GeneralCK/Certificates/E8TAxisZero0022Certified, GeneralCK/Certificates/E8TAxisZero0023Certified, GeneralCK/Certificates/E8TAxisZero0024Certified, GeneralCK/Certificates/E8TAxisZero0025Certified, GeneralCK/Certificates/E8TAxisZero0026Certified, GeneralCK/Certificates/E8TAxisZero0027Certified, GeneralCK/Certificates/E8TAxisZero0028Certified, GeneralCK/Certificates/E8TAxisZero0029Certified, GeneralCK/Certificates/E8TAxisZero0030Certified, GeneralCK/Certificates/E8TAxisZero0031Certified, GeneralCK/Certificates/E8TAxisZero0032Certified, GeneralCK/Certificates/E8TAxisZero0033Certified, GeneralCK/Certificates/E8TAxisZero0034Certified, GeneralCK/Certificates/E8TAxisZero0035Certified, GeneralCK/Certificates/E8TAxisZero0036Certified, GeneralCK/Certificates/E8TAxisZero0037Certified) (piece 1 of 19).lean)

import Definitions.hex_17.hex_0f.Def_CK_GeneralCK_Certificates_E8TAxisZero0016CertifiedArithmetic__15
import Definitions.hex_02.hex_55.Def_CK_GeneralCK_Certificates_E8TAxisZero0019EndpointWitnesses
import Definitions.hex_e3.hex_54.Def_CK_GeneralCK_Certificates_E8TAxisRegularCellCertificateSchema
import Definitions.hex_71.hex_10.Def_CK_GeneralCK_Certificates_E8TAxisZero0020EndpointWitnesses
import Definitions.hex_e1.hex_bb.Def_CK_GeneralCK_Certificates_E8TAxisZero0021EndpointWitnesses
import Definitions.hex_9d.hex_d0.Def_CK_GeneralCK_Certificates_E8TAxisZero0022EndpointWitnesses
import Definitions.hex_6b.hex_db.Def_CK_GeneralCK_Certificates_E8TAxisZero0023EndpointWitnesses
import Definitions.hex_ff.hex_4e.Def_CK_GeneralCK_Certificates_E8TAxisZero0024EndpointWitnesses
import Definitions.hex_97.hex_c0.Def_CK_GeneralCK_Certificates_E8TAxisZero0025EndpointWitnesses
import Definitions.hex_22.hex_b8.Def_CK_GeneralCK_Certificates_E8TAxisZero0026EndpointWitnesses
import Definitions.hex_07.hex_f4.Def_CK_GeneralCK_Certificates_E8TAxisZero0027EndpointWitnesses
import Definitions.hex_a0.hex_fe.Def_CK_GeneralCK_Certificates_E8TAxisZero0028EndpointWitnesses
import Definitions.hex_9a.hex_6e.Def_CK_GeneralCK_Certificates_E8TAxisZero0029EndpointWitnesses
import Definitions.hex_57.hex_93.Def_CK_GeneralCK_Certificates_E8TAxisZero0030EndpointWitnesses
import Definitions.hex_9b.hex_3e.Def_CK_GeneralCK_Certificates_E8TAxisZero0031CertifiedArithmetic__16
import Definitions.hex_a1.hex_a4.Def_CK_GeneralCK_Certificates_E8TAxisZero0031EndpointWitnesses
import Definitions.hex_c2.hex_d8.Def_CK_GeneralCK_Certificates_E8TAxisZero0032EndpointWitnesses
import Definitions.hex_bf.hex_eb.Def_CK_GeneralCK_Certificates_E8TAxisZero0033EndpointWitnesses
import Definitions.hex_03.hex_23.Def_CK_GeneralCK_Certificates_E8TAxisZero0034EndpointWitnesses
import Definitions.hex_4d.hex_b3.Def_CK_GeneralCK_Certificates_E8TAxisZero0035EndpointWitnesses
import Definitions.hex_89.hex_a4.Def_CK_GeneralCK_Certificates_E8TAxisZero0036EndpointWitnesses
import Definitions.hex_e2.hex_1e.Def_CK_GeneralCK_Certificates_E8TAxisZero0037EndpointWitnesses

-- ===== source module GeneralCK.Certificates.E8TAxisZero0019Certified =====
section

namespace GeneralCK.Certificates.E8TAxisZero0019Certified
open GeneralCK Set DyadicInterval E8TAxisMixedCoefficients E8TAxisPartitionKernel
open E8TAxisRegularGermJet E8TAxisRegularDirectionalJet
open E8TAxisZero0019Geometry E8TAxisZero0019CertifiedArithmetic

theorem centerBoxes_contains : centerBoxes.ContainsRegularAt centerS centerT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply E8TAxisZero0019GraphCenterA.regular_contains
    norm_num [centerT]
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisZero0019EndpointWitnesses.centerB_covers
    have hh := E8TAxisZero0019GraphCenterB.qJetBox_contains ha hpos
    have hp : 0 < E8TAxisStableScalar.Y a := E8TAxisStableScalar.Y_pos hpos
    have hr := E8TAxisRegularGermJet.DyadicJet5Enclosure.Contains.regular_of_pos hh hp
    rw [hy] at hr
    exact hr
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisZero0019EndpointWitnesses.centerC_covers
    have hh := E8TAxisZero0019GraphCenterC.qJetBox_contains ha hpos
    have hp : 0 < E8TAxisStableScalar.Y a := E8TAxisStableScalar.Y_pos hpos
    have hr := E8TAxisRegularGermJet.DyadicJet5Enclosure.Contains.regular_of_pos hh hp
    rw [hy] at hr
    exact hr
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisZero0019EndpointWitnesses.centerD_covers
    have hh := E8TAxisZero0019GraphCenterD.qJetBox_contains ha hpos
    have hp : 0 < E8TAxisStableScalar.Y a := E8TAxisStableScalar.Y_pos hpos
    have hr := E8TAxisRegularGermJet.DyadicJet5Enclosure.Contains.regular_of_pos hh hp
    rw [hy] at hr
    exact hr

theorem wholeBoxes_contains {s t : ℝ} (h : InCell s t) :
    wholeBoxes.ContainsRegularAt s t := by
  rcases h with ⟨hsl, hsu, htl, htu⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply E8TAxisZero0019GraphWholeA.regular_contains
    simpa [tLower, tUpper] using (show t ∈ Icc tLower tUpper from ⟨htl, htu⟩)
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisZero0019EndpointWitnesses.wholeB_covers_slope
      (s := 2*s+t) ⟨by linarith, by linarith⟩
    have hh := E8TAxisZero0019GraphWholeB.qJetBox_contains ha hpos
    have hp : 0 < E8TAxisStableScalar.Y a := E8TAxisStableScalar.Y_pos hpos
    have hr := E8TAxisRegularGermJet.DyadicJet5Enclosure.Contains.regular_of_pos hh hp
    rwa [hy] at hr
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisZero0019EndpointWitnesses.wholeC_covers_slope
      (s := s+t) ⟨by linarith, by linarith⟩
    have hh := E8TAxisZero0019GraphWholeC.qJetBox_contains ha hpos
    have hp : 0 < E8TAxisStableScalar.Y a := E8TAxisStableScalar.Y_pos hpos
    have hr := E8TAxisRegularGermJet.DyadicJet5Enclosure.Contains.regular_of_pos hh hp
    rwa [hy] at hr
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisZero0019EndpointWitnesses.wholeD_covers_slope
      (s := s) ⟨by linarith, by linarith⟩
    have hh := E8TAxisZero0019GraphWholeD.qJetBox_contains ha hpos
    have hp : 0 < E8TAxisStableScalar.Y a := E8TAxisStableScalar.Y_pos hpos
    have hr := E8TAxisRegularGermJet.DyadicJet5Enclosure.Contains.regular_of_pos hh hp
    rwa [hy] at hr

theorem upperSlope_mem : 2 * sUpper + tUpper ∈ e8SlopeRange := by
  obtain ⟨a, _, ha, hy⟩ := E8TAxisZero0019EndpointWitnesses.wholeB_covers_slope
    (s := 2*sUpper+tUpper) ⟨by
      norm_num [sLower, sUpper, tLower, tUpper], le_rfl⟩
  rw [← hy]
  exact ⟨E8TAxisStableScalar.X a, E8TAxisStableScalar.X_pos ha,
    E8TAxisStableScalar.e8Theta_X ha⟩

noncomputable def certificate : E8TAxisRegularCellCertificateSchema.Certificate precision :=
  ⟨rectangle, centerS, centerT, data⟩

theorem inputs_range {s t : ℝ} (h : rectangle.Covers s t) : InputsInRange s t :=
  E8TAxisRegularCellCertificateSchema.inputsInRange_of_rectangle
    (by norm_num [rectangle, sLower]) (by norm_num [rectangle, tLower]) upperSlope_mem h

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  apply E8TAxisRegularCellCertificateSchema.Certificate.positiveAt certificate
  · simpa [certificate, rectangle, Rect.Covers, InCell] using center_mem
  · intro s t h
    exact inputs_range h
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
  · exact h

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

#print axioms centerBoxes_contains
#print axioms wholeBoxes_contains
#print axioms positiveAt
#print axioms cellPositive
end GeneralCK.Certificates.E8TAxisZero0019Certified

end



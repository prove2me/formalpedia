-- Prove2me | Definitions.hex_a5.hex_9b.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage000__16_q09
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage000__16_q09
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T02:30:12.216315+00:00
-- url     : https://prove2.me/theorems/a59bc3be-771c-49bc-b898-8b566b97e7bb
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (+15 modules: GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage001, General…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (+15 modules: GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage001, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage002, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage003, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage004, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage005, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage006, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage007, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage008, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage009, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage010, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage011, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage012, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage013, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage014, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage015) (piece 10 of 16)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (+15 modules: GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage001, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage002, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage003, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage004, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage005, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage006, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage007, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage008, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage009, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage010, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage011, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage012, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage013, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage014, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage015) (piece 10 of 16)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (+15 modules: GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage001, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage002, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage003, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage004, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage005, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage006, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage007, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage008, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage009, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage010, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage011, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage012, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage013, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage014, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage015) (piece 10 of 16) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage000 (+15 modules: GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage001, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage002, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage003, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage004, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage005, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage006, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage007, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage008, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage009, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage010, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage011, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage012, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage013, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage014, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage015) (piece 10 of 16).lean)

import Definitions.hex_ed.hex_fa.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage000__16_q08
import Definitions.hex_e4.hex_7e.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Cell0144__4
import Definitions.hex_4c.hex_4b.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Cell0148__4
import Definitions.hex_78.hex_05.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Cell0152__4
import Definitions.hex_63.hex_1f.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Cell0156__4

-- ===== source module GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage009 =====
section
namespace GeneralCK.Certificates.ReflectionMidpointNextBandFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000
theorem coverage009 {a z : ℝ} (ha : Bounds (423/2500) (431/2500) a)
    (hz : Bounds (406621/5000000) (17/200) z) : 0 < curvature a (a*z) := by
  by_cases h0 : a ≤ (427/2500:ℝ)
  · by_cases h1 : a ≤ (17/100:ℝ)
    · by_cases h2 : a ≤ (106/625:ℝ)
      · by_cases h3 : a ≤ (847/5000:ℝ)
        · exact Cell0144.curvature_pos ⟨ha.1,h3⟩ hz
        · exact Cell0145.curvature_pos ⟨(le_of_lt (lt_of_not_ge h3)),h2⟩ hz
      · by_cases h4 : a ≤ (849/5000:ℝ)
        · exact Cell0146.curvature_pos ⟨(le_of_lt (lt_of_not_ge h2)),h4⟩ hz
        · exact Cell0147.curvature_pos ⟨(le_of_lt (lt_of_not_ge h4)),h1⟩ hz
    · by_cases h5 : a ≤ (213/1250:ℝ)
      · by_cases h6 : a ≤ (851/5000:ℝ)
        · exact Cell0148.curvature_pos ⟨(le_of_lt (lt_of_not_ge h1)),h6⟩ hz
        · exact Cell0149.curvature_pos ⟨(le_of_lt (lt_of_not_ge h6)),h5⟩ hz
      · by_cases h7 : a ≤ (853/5000:ℝ)
        · exact Cell0150.curvature_pos ⟨(le_of_lt (lt_of_not_ge h5)),h7⟩ hz
        · exact Cell0151.curvature_pos ⟨(le_of_lt (lt_of_not_ge h7)),h0⟩ hz
  · by_cases h8 : a ≤ (429/2500:ℝ)
    · by_cases h9 : a ≤ (107/625:ℝ)
      · by_cases h10 : a ≤ (171/1000:ℝ)
        · exact Cell0152.curvature_pos ⟨(le_of_lt (lt_of_not_ge h0)),h10⟩ hz
        · exact Cell0153.curvature_pos ⟨(le_of_lt (lt_of_not_ge h10)),h9⟩ hz
      · by_cases h11 : a ≤ (857/5000:ℝ)
        · exact Cell0154.curvature_pos ⟨(le_of_lt (lt_of_not_ge h9)),h11⟩ hz
        · exact Cell0155.curvature_pos ⟨(le_of_lt (lt_of_not_ge h11)),h8⟩ hz
    · by_cases h12 : a ≤ (43/250:ℝ)
      · by_cases h13 : a ≤ (859/5000:ℝ)
        · exact Cell0156.curvature_pos ⟨(le_of_lt (lt_of_not_ge h8)),h13⟩ hz
        · exact Cell0157.curvature_pos ⟨(le_of_lt (lt_of_not_ge h13)),h12⟩ hz
      · by_cases h14 : a ≤ (861/5000:ℝ)
        · exact Cell0158.curvature_pos ⟨(le_of_lt (lt_of_not_ge h12)),h14⟩ hz
        · exact Cell0159.curvature_pos ⟨(le_of_lt (lt_of_not_ge h14)),ha.2⟩ hz
end GeneralCK.Certificates.ReflectionMidpointNextBandFamily

end



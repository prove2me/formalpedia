-- Prove2me | Definitions.hex_3b.hex_5b.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_FullCertificate_t00
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_FullCertificate_t00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T23:00:27.049003+00:00
-- url     : https://prove2.me/theorems/3b5b8981-e502-4323-a5be-9106ee9a2b8b
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextFamily.FullCertificate (proof part of full_midpoint_next_strip)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextFamily.FullCertificate (proof part of full_midpoint_next_strip)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextFamily.FullCertificate (proof part of full_midpoint_next_strip)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextFamily.FullCertificate (proof part of full_midpoint_next_strip) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextFamily/FullCertificate (proof part of full_midpoint_next_strip).lean)

import Definitions.hex_cf.hex_df.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage000__19

namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem full_midpoint_next_strip_t00 {a z : ℝ} (ha : Bounds (3/20) (999/1000) a)
    (hz : Bounds (1/100) (1/20) z) (h0 : a≤(291/1000:ℝ)) (h1 : a≤(479/2500:ℝ)) :
    0<curvature a (a*z) := by
  by_cases h2 : a≤(423/2500:ℝ)
  · by_cases h3 : a≤(399/2500:ℝ)
    · by_cases h4 : a≤(383/2500:ℝ)
      · exact coverage000 ⟨ha.1,h4⟩ hz
      · by_cases h5 : a≤(391/2500:ℝ)
        · exact coverage001 ⟨(le_of_lt (lt_of_not_ge h4)),h5⟩ hz
        · exact coverage002 ⟨(le_of_lt (lt_of_not_ge h5)),h3⟩ hz
    · by_cases h6 : a≤(407/2500:ℝ)
      · exact coverage003 ⟨(le_of_lt (lt_of_not_ge h3)),h6⟩ hz
      · by_cases h7 : a≤(83/500:ℝ)
        · exact coverage004 ⟨(le_of_lt (lt_of_not_ge h6)),h7⟩ hz
        · exact coverage005 ⟨(le_of_lt (lt_of_not_ge h7)),h2⟩ hz
  · by_cases h8 : a≤(447/2500:ℝ)
    · by_cases h9 : a≤(431/2500:ℝ)
      · exact coverage006 ⟨(le_of_lt (lt_of_not_ge h2)),h9⟩ hz
      · by_cases h10 : a≤(439/2500:ℝ)
        · exact coverage007 ⟨(le_of_lt (lt_of_not_ge h9)),h10⟩ hz
        · exact coverage008 ⟨(le_of_lt (lt_of_not_ge h10)),h8⟩ hz
    · by_cases h11 : a≤(463/2500:ℝ)
      · by_cases h12 : a≤(91/500:ℝ)
        · exact coverage009 ⟨(le_of_lt (lt_of_not_ge h8)),h12⟩ hz
        · exact coverage010 ⟨(le_of_lt (lt_of_not_ge h12)),h11⟩ hz
      · by_cases h13 : a≤(471/2500:ℝ)
        · exact coverage011 ⟨(le_of_lt (lt_of_not_ge h11)),h13⟩ hz
        · exact coverage012 ⟨(le_of_lt (lt_of_not_ge h13)),h1⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextFamily



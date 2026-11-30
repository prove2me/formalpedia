-- Prove2me | Definitions.hex_75.hex_00.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage000__19_q10_c03
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage000__19_q10_c03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T04:17:07.370166+00:00
-- url     : https://prove2.me/theorems/750056d1-cf87-4e82-92b8-3284a2a5265f
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage010)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage010)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage010)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage010) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage000 (proof part of coverage010).lean)

import Definitions.hex_c0.hex_12.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0163__4
import Definitions.hex_6a.hex_82.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0167__4

namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage010_part_03 {a z : ℝ} (ha : Bounds (91/500) (463/2500) a)
    (hz : Bounds (1/100) (1/20) z) (h0 : a≤(459/2500:ℝ)) (h1 : ¬ (a≤(457/2500:ℝ))) (h5 : ¬ (a≤(229/1250:ℝ))) :
    0<curvature a (a*z) := by
  by_cases h7 : a≤(917/5000:ℝ)
  · exact Cell0166.curvature_pos ⟨(le_of_lt (lt_of_not_ge h5)),h7⟩ hz
  · exact Cell0167.curvature_pos ⟨(le_of_lt (lt_of_not_ge h7)),h0⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextFamily



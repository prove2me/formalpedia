-- Prove2me | Definitions.hex_ba.hex_29.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage000__31_c01
-- name    : CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage000__31_c01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T21:19:54.27399+00:00
-- url     : https://prove2.me/theorems/ba29dc3e-db48-430c-aece-ddce4df40496
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage030)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage030)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage030)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage030) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointExtensionFamily/Coverage000 (proof part of coverage030).lean)

import Definitions.hex_e4.hex_85.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Cell0469__4
import Definitions.hex_82.hex_41.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Cell0473__4

namespace GeneralCK.Certificates.ReflectionMidpointExtensionFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage030_part_01 {a z : ℝ} (ha : Bounds (453/2000) (497/2000) a)
    (hz : Bounds (81/1000) (2033/25000) z) (h0 : a ≤ (473/2000:ℝ)) (h1 : a ≤ (461/2000:ℝ)) (h2 : ¬ (a ≤ (457/2000:ℝ))) :
    0 < curvature a (a*z) := by
  by_cases h4 : a ≤ (459/2000:ℝ)
  · exact Cell0472.curvature_pos ⟨(le_of_lt (lt_of_not_ge h2)),h4⟩ hz
  · exact Cell0473.curvature_pos ⟨(le_of_lt (lt_of_not_ge h4)),h1⟩ hz

end GeneralCK.Certificates.ReflectionMidpointExtensionFamily



-- Prove2me | Definitions.hex_42.hex_11.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage031__23_q04_c03
-- name    : CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage031__23_q04_c03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T15:26:13.910134+00:00
-- url     : https://prove2.me/theorems/42111a71-8b68-4e76-918a-4d0b7a93624b
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage031 (proof part of coverage035)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage031 (proof part of coverage035)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage031 (proof part of coverage035)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage031 (proof part of coverage035) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointExtensionFamily/Coverage031 (proof part of coverage035).lean)

import Definitions.hex_13.hex_f8.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Cell0555__4

namespace GeneralCK.Certificates.ReflectionMidpointExtensionFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage035_part_03 {a z : ℝ} (ha : Bounds (361/500) (999/1000) a)
    (hz : Bounds (81/1000) (2033/25000) z) (h0 : ¬ (a ≤ (17/20:ℝ))) (h4 : ¬ (a ≤ (93/100:ℝ))) :
    0 < curvature a (a*z) := by
  by_cases h6 : a ≤ (97/100:ℝ)
  · exact Cell0556.curvature_pos ⟨(le_of_lt (lt_of_not_ge h4)),h6⟩ hz
  · by_cases h7 : a ≤ (249/250:ℝ)
    · exact Cell0557.curvature_pos ⟨(le_of_lt (lt_of_not_ge h6)),h7⟩ hz
    · exact Cell0558.curvature_pos ⟨(le_of_lt (lt_of_not_ge h7)),ha.2⟩ hz

end GeneralCK.Certificates.ReflectionMidpointExtensionFamily



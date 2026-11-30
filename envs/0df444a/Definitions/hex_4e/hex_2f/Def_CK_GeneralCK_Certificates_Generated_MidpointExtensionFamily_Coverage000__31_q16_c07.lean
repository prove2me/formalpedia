-- Prove2me | Definitions.hex_4e.hex_2f.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage000__31_q16_c07
-- name    : CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage000__31_q16_c07
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T21:39:57.731627+00:00
-- url     : https://prove2.me/theorems/4e2f2a15-de54-4d00-8dcd-3b5ac2cbe73c
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage016)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage016)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage016)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage016) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointExtensionFamily/Coverage000 (proof part of coverage016).lean)

import Definitions.hex_fa.hex_81.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Cell0267__4
import Definitions.hex_e1.hex_e9.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Cell0271__4

namespace GeneralCK.Certificates.ReflectionMidpointExtensionFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage016_part_07 {a z : ℝ} (ha : Bounds (239/500) (163/200) a)
    (hz : Bounds (1/20) (81/1000) z) (h0 : ¬ (a ≤ (299/500:ℝ))) (h8 : ¬ (a ≤ (69/100:ℝ))) (h12 : ¬ (a ≤ (187/250:ℝ))) :
    0 < curvature a (a*z) := by
  by_cases h14 : a ≤ (39/50:ℝ)
  · exact Cell0270.curvature_pos ⟨(le_of_lt (lt_of_not_ge h12)),h14⟩ hz
  · exact Cell0271.curvature_pos ⟨(le_of_lt (lt_of_not_ge h14)),ha.2⟩ hz

end GeneralCK.Certificates.ReflectionMidpointExtensionFamily



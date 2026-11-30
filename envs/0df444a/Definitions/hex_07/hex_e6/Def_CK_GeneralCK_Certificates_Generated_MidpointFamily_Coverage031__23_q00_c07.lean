-- Prove2me | Definitions.hex_07.hex_e6.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage031__23_q00_c07
-- name    : CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage031__23_q00_c07
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T19:16:55.880983+00:00
-- url     : https://prove2.me/theorems/07e6d07c-670c-441e-89b7-41a591d3d1f5
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage031)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage031)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage031)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage031) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointFamily/Coverage031 (proof part of coverage031).lean)

import Definitions.hex_69.hex_d7.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Cell0507__4
import Definitions.hex_31.hex_4e.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Cell0511__4

namespace GeneralCK.Certificates.ReflectionMidpointFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage031_part_07 {a z : ℝ} (ha : Bounds (173/500) (181/500) a)
    (hz : Bounds (1/1000) (1/100) z) (h0 : ¬ (a≤(177/500:ℝ))) (h8 : ¬ (a≤(179/500:ℝ))) (h12 : ¬ (a≤(9/25:ℝ))) :
    0<curvature a (a*z) := by
  by_cases h14 : a≤(361/1000:ℝ)
  · exact Cell0510.curvature_pos ⟨(le_of_lt (lt_of_not_ge h12)),h14⟩ hz
  · exact Cell0511.curvature_pos ⟨(le_of_lt (lt_of_not_ge h14)),ha.2⟩ hz

end GeneralCK.Certificates.ReflectionMidpointFamily



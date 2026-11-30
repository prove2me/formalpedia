-- Prove2me | Definitions.hex_0e.hex_0b.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage031__23_q16_c07
-- name    : CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage031__23_q16_c07
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T08:28:37.218504+00:00
-- url     : https://prove2.me/theorems/0e0b8511-d0da-40cc-a607-b2942365f7c7
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage047)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage047)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage047)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage047) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointFamily/Coverage031 (proof part of coverage047).lean)

import Definitions.hex_30.hex_73.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Cell0765__3

namespace GeneralCK.Certificates.ReflectionMidpointFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage047_part_07 {a z : ℝ} (ha : Bounds (88/125) (92/125) a)
    (hz : Bounds (1/1000) (1/100) z) (h0 : ¬ (a≤(18/25:ℝ))) (h8 : ¬ (a≤(91/125:ℝ))) (h12 : ¬ (a≤(183/250:ℝ))) :
    0<curvature a (a*z) := by
  by_cases h14 : a≤(367/500:ℝ)
  · exact Cell0766.curvature_pos ⟨(le_of_lt (lt_of_not_ge h12)),h14⟩ hz
  · exact Cell0767.curvature_pos ⟨(le_of_lt (lt_of_not_ge h14)),ha.2⟩ hz

end GeneralCK.Certificates.ReflectionMidpointFamily



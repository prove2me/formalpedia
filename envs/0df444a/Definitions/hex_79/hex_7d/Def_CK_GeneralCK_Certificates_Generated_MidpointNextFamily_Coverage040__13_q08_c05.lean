-- Prove2me | Definitions.hex_79.hex_7d.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c05
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c05
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T01:33:39.414755+00:00
-- url     : https://prove2.me/theorems/797da45c-888f-404d-b028-9cace3367b78
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (proof part of coverage048)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (proof part of coverage048)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (proof part of coverage048)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (proof part of coverage048) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage040 (proof part of coverage048).lean)

import Definitions.hex_24.hex_7f.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0776__4

namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage048_part_05 {a z : ℝ} (ha : Bounds (92/125) (96/125) a)
    (hz : Bounds (1/100) (1/20) z) (h0 : ¬ (a≤(94/125:ℝ))) (h8 : a≤(19/25:ℝ)) (h9 : ¬ (a≤(189/250:ℝ))) :
    0<curvature a (a*z) := by
  by_cases h11 : a≤(379/500:ℝ)
  · exact Cell0778.curvature_pos ⟨(le_of_lt (lt_of_not_ge h9)),h11⟩ hz
  · exact Cell0779.curvature_pos ⟨(le_of_lt (lt_of_not_ge h11)),h8⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextFamily



-- Prove2me | Definitions.hex_ff.hex_1b.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c02
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T01:32:24.754468+00:00
-- url     : https://prove2.me/theorems/ff1b0a32-0c7a-4f71-85b4-437feedf0570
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

import Definitions.hex_98.hex_3d.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0770__3
import Definitions.hex_4d.hex_03.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0773__3

namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage048_part_02 {a z : ℝ} (ha : Bounds (92/125) (96/125) a)
    (hz : Bounds (1/100) (1/20) z) (h0 : a≤(94/125:ℝ)) (h1 : ¬ (a≤(93/125:ℝ))) (h5 : a≤(187/250:ℝ)) :
    0<curvature a (a*z) := by
  by_cases h6 : a≤(373/500:ℝ)
  · exact Cell0772.curvature_pos ⟨(le_of_lt (lt_of_not_ge h1)),h6⟩ hz
  · exact Cell0773.curvature_pos ⟨(le_of_lt (lt_of_not_ge h6)),h5⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextFamily



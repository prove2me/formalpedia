-- Prove2me | Definitions.hex_51.hex_34.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02_c02
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02_c02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T19:59:33.973259+00:00
-- url     : https://prove2.me/theorems/51345855-8053-4685-b074-2fb81a09c4d6
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (proof part of coverage042)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (proof part of coverage042)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (proof part of coverage042)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (proof part of coverage042) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage040 (proof part of coverage042).lean)

import Definitions.hex_6c.hex_d5.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0673__4
import Definitions.hex_3b.hex_16.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0677__4

namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage042_part_02 {a z : ℝ} (ha : Bounds (68/125) (72/125) a)
    (hz : Bounds (1/100) (1/20) z) (h0 : a≤(14/25:ℝ)) (h1 : ¬ (a≤(69/125:ℝ))) (h5 : a≤(139/250:ℝ)) :
    0<curvature a (a*z) := by
  by_cases h6 : a≤(277/500:ℝ)
  · exact Cell0676.curvature_pos ⟨(le_of_lt (lt_of_not_ge h1)),h6⟩ hz
  · exact Cell0677.curvature_pos ⟨(le_of_lt (lt_of_not_ge h6)),h5⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextFamily



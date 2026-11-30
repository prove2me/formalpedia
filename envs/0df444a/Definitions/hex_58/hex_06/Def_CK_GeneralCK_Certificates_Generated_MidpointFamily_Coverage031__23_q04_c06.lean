-- Prove2me | Definitions.hex_58.hex_06.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage031__23_q04_c06
-- name    : CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage031__23_q04_c06
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T23:07:23.059453+00:00
-- url     : https://prove2.me/theorems/580693b3-d5f0-4d89-9380-0c1ddae2fae0
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage035)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage035)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage035)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage035) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointFamily/Coverage031 (proof part of coverage035).lean)

import Definitions.hex_e7.hex_45.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Cell0569__4
import Definitions.hex_00.hex_f7.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Cell0573__4

namespace GeneralCK.Certificates.ReflectionMidpointFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage035_part_06 {a z : ℝ} (ha : Bounds (41/100) (213/500) a)
    (hz : Bounds (1/1000) (1/100) z) (h0 : ¬ (a≤(209/500:ℝ))) (h8 : ¬ (a≤(211/500:ℝ))) (h12 : a≤(53/125:ℝ)) :
    0<curvature a (a*z) := by
  by_cases h13 : a≤(423/1000:ℝ)
  · exact Cell0572.curvature_pos ⟨(le_of_lt (lt_of_not_ge h8)),h13⟩ hz
  · exact Cell0573.curvature_pos ⟨(le_of_lt (lt_of_not_ge h13)),h12⟩ hz

end GeneralCK.Certificates.ReflectionMidpointFamily



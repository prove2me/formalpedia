-- Prove2me | Definitions.hex_2c.hex_90.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage000__19_q07_c05
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage000__19_q07_c05
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T23:55:48.840308+00:00
-- url     : https://prove2.me/theorems/2c90b3a4-8db3-4071-b09b-3393607e189a
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage007)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage007)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage007)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage007) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage000 (proof part of coverage007).lean)

import Definitions.hex_be.hex_da.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0119__4
import Definitions.hex_d0.hex_df.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0123

namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage007_part_05 {a z : ℝ} (ha : Bounds (431/2500) (439/2500) a)
    (hz : Bounds (1/100) (1/20) z) (h0 : ¬ (a≤(87/500:ℝ))) (h8 : a≤(437/2500:ℝ)) (h9 : ¬ (a≤(109/625:ℝ))) :
    0<curvature a (a*z) := by
  by_cases h11 : a≤(873/5000:ℝ)
  · exact Cell0122.curvature_pos ⟨(le_of_lt (lt_of_not_ge h9)),h11⟩ hz
  · exact Cell0123.curvature_pos ⟨(le_of_lt (lt_of_not_ge h11)),h8⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextFamily



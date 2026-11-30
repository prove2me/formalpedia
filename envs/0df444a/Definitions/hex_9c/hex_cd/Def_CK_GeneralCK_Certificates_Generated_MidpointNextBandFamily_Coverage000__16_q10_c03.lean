-- Prove2me | Definitions.hex_9c.hex_cd.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage000__16_q10_c03
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage000__16_q10_c03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T03:35:54.37398+00:00
-- url     : https://prove2.me/theorems/9ccd3c54-33b3-4120-b3d1-06b27b759192
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage010)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage010)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage010)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage010) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage000 (proof part of coverage010).lean)

import Definitions.hex_df.hex_13.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Cell0164__3
import Definitions.hex_8e.hex_a1.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Cell0167__4

namespace GeneralCK.Certificates.ReflectionMidpointNextBandFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage010_part_03 {a z : ℝ} (ha : Bounds (431/2500) (439/2500) a)
    (hz : Bounds (406621/5000000) (17/200) z) (h0 : a ≤ (87/500:ℝ)) (h1 : ¬ (a ≤ (433/2500:ℝ))) (h5 : ¬ (a ≤ (217/1250:ℝ))) :
    0 < curvature a (a*z) := by
  by_cases h7 : a ≤ (869/5000:ℝ)
  · exact Cell0166.curvature_pos ⟨(le_of_lt (lt_of_not_ge h5)),h7⟩ hz
  · exact Cell0167.curvature_pos ⟨(le_of_lt (lt_of_not_ge h7)),h0⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextBandFamily



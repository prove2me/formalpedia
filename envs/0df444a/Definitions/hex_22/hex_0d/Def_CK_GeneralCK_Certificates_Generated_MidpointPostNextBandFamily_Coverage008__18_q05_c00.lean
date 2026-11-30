-- Prove2me | Definitions.hex_22.hex_0d.Def_CK_GeneralCK_Certificates_Generated_MidpointPostNextBandFamily_Coverage008__18_q05_c00
-- name    : CK_GeneralCK_Certificates_Generated_MidpointPostNextBandFamily_Coverage008__18_q05_c00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T09:22:35.596022+00:00
-- url     : https://prove2.me/theorems/220d62ef-e8cd-431c-be79-9b52a0846b4e
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointPostNextBandFamily.Coverage008 (proof part of coverage013)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointPostNextBandFamily.Coverage008 (proof part of coverage013)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointPostNextBandFamily.Coverage008 (proof part of coverage013)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointPostNextBandFamily.Coverage008 (proof part of coverage013) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointPostNextBandFamily/Coverage008 (proof part of coverage013).lean)

import Definitions.hex_a1.hex_b2.Def_CK_GeneralCK_Certificates_Generated_MidpointPostNextBandFamily_Cell0207__2
import Definitions.hex_d7.hex_10.Def_CK_GeneralCK_Certificates_Generated_MidpointPostNextBandFamily_Cell0209__3

namespace GeneralCK.Certificates.ReflectionMidpointPostNextBandFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage013_part_00 {a z : ℝ} (ha : Bounds (22/125) (897/5000) a)
    (hz : Bounds (17/200) (43/500) z) (h0 : a ≤ (111/625:ℝ)) (h1 : a ≤ (221/1250:ℝ)) (h2 : a ≤ (441/2500:ℝ)) :
    0 < curvature a (a*z) := by
  by_cases h3 : a ≤ (881/5000:ℝ)
  · exact Cell0208.curvature_pos ⟨ha.1,h3⟩ hz
  · exact Cell0209.curvature_pos ⟨(le_of_lt (lt_of_not_ge h3)),h2⟩ hz

end GeneralCK.Certificates.ReflectionMidpointPostNextBandFamily



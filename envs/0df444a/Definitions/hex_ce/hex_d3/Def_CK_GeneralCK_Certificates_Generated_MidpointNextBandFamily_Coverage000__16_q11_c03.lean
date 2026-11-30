-- Prove2me | Definitions.hex_ce.hex_d3.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage000__16_q11_c03
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage000__16_q11_c03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T04:44:26.789166+00:00
-- url     : https://prove2.me/theorems/ced3524d-0e7d-455f-a2ba-d2dc464b07a0
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage011)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage011)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage011)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage011) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage000 (proof part of coverage011).lean)

import Definitions.hex_58.hex_61.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Cell0180__3
import Definitions.hex_c3.hex_b0.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Cell0183__3

namespace GeneralCK.Certificates.ReflectionMidpointNextBandFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage011_part_03 {a z : ℝ} (ha : Bounds (439/2500) (113/625) a)
    (hz : Bounds (406621/5000000) (17/200) z) (h0 : a ≤ (111/625:ℝ)) (h1 : ¬ (a ≤ (441/2500:ℝ))) (h5 : ¬ (a ≤ (221/1250:ℝ))) :
    0 < curvature a (a*z) := by
  by_cases h7 : a ≤ (443/2500:ℝ)
  · exact Cell0182.curvature_pos ⟨(le_of_lt (lt_of_not_ge h5)),h7⟩ hz
  · exact Cell0183.curvature_pos ⟨(le_of_lt (lt_of_not_ge h7)),h0⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextBandFamily



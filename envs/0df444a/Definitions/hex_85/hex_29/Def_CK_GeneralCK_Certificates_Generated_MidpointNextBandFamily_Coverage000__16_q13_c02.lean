-- Prove2me | Definitions.hex_85.hex_29.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage000__16_q13_c02
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage000__16_q13_c02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T07:50:20.247973+00:00
-- url     : https://prove2.me/theorems/8529d70d-e9a4-4aaf-ae00-93a6b4f263a5
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage013)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage013)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage013)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage000 (proof part of coverage013) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage000 (proof part of coverage013).lean)

import Definitions.hex_51.hex_cd.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Cell0209__4
import Definitions.hex_4f.hex_7a.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Cell0213__4

namespace GeneralCK.Certificates.ReflectionMidpointNextBandFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage013_part_02 {a z : ℝ} (ha : Bounds (117/625) (39/200) a)
    (hz : Bounds (406621/5000000) (17/200) z) (h0 : a ≤ (119/625:ℝ)) (h1 : ¬ (a ≤ (118/625:ℝ))) (h5 : a ≤ (237/1250:ℝ)) :
    0 < curvature a (a*z) := by
  by_cases h6 : a ≤ (473/2500:ℝ)
  · exact Cell0212.curvature_pos ⟨(le_of_lt (lt_of_not_ge h1)),h6⟩ hz
  · exact Cell0213.curvature_pos ⟨(le_of_lt (lt_of_not_ge h6)),h5⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextBandFamily



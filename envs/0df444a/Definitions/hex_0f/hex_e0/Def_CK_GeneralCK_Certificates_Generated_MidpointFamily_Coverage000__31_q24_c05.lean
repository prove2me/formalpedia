-- Prove2me | Definitions.hex_0f.hex_e0.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage000__31_q24_c05
-- name    : CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage000__31_q24_c05
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-03T00:14:50.554336+00:00
-- url     : https://prove2.me/theorems/0fe058e2-9c93-47d4-a0d9-be566d17aa2d
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage000 (proof part of coverage024)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage000 (proof part of coverage024)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage000 (proof part of coverage024)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointFamily.Coverage000 (proof part of coverage024) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointFamily/Coverage000 (proof part of coverage024).lean)

import Definitions.hex_b5.hex_a8.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Cell0394__4

namespace GeneralCK.Certificates.ReflectionMidpointFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage024_part_05 {a z : ℝ} (ha : Bounds (267/1000) (11/40) a)
    (hz : Bounds (1/1000) (1/100) z) (h0 : ¬ (a≤(271/1000:ℝ))) (h8 : a≤(273/1000:ℝ)) (h9 : ¬ (a≤(34/125:ℝ))) :
    0<curvature a (a*z) := by
  by_cases h11 : a≤(109/400:ℝ)
  · exact Cell0394.curvature_pos ⟨(le_of_lt (lt_of_not_ge h9)),h11⟩ hz
  · exact Cell0395.curvature_pos ⟨(le_of_lt (lt_of_not_ge h11)),h8⟩ hz

end GeneralCK.Certificates.ReflectionMidpointFamily



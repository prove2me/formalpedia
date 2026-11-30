-- Prove2me | Definitions.hex_a0.hex_27.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage000__31_q24_c07
-- name    : CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage000__31_q24_c07
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T04:39:22.987066+00:00
-- url     : https://prove2.me/theorems/a02712cf-95ad-42c1-b9ed-5cce5f0b82cb
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage024)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage024)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage024)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage024) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointExtensionFamily/Coverage000 (proof part of coverage024).lean)

import Definitions.hex_3c.hex_13.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Cell0386__4

namespace GeneralCK.Certificates.ReflectionMidpointExtensionFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage024_part_07 {a z : ℝ} (ha : Bounds (843/5000) (7/40) a)
    (hz : Bounds (81/1000) (2033/25000) z) (h0 : ¬ (a ≤ (859/5000:ℝ))) (h8 : ¬ (a ≤ (867/5000:ℝ))) (h12 : ¬ (a ≤ (871/5000:ℝ))) :
    0 < curvature a (a*z) := by
  by_cases h14 : a ≤ (873/5000:ℝ)
  · exact Cell0388.curvature_pos ⟨(le_of_lt (lt_of_not_ge h12)),h14⟩ hz
  · exact Cell0389.curvature_pos ⟨(le_of_lt (lt_of_not_ge h14)),ha.2⟩ hz

end GeneralCK.Certificates.ReflectionMidpointExtensionFamily



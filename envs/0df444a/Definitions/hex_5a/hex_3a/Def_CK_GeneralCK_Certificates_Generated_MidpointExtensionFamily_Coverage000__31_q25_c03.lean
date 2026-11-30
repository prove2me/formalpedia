-- Prove2me | Definitions.hex_5a.hex_3a.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage000__31_q25_c03
-- name    : CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage000__31_q25_c03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T06:02:13.015854+00:00
-- url     : https://prove2.me/theorems/5a3acfa1-416a-4275-93e3-14743f1fe1d9
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage025)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage025)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage025)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage000 (proof part of coverage025) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointExtensionFamily/Coverage000 (proof part of coverage025).lean)

import Definitions.hex_a0.hex_76.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Cell0394__3
import Definitions.hex_41.hex_a9.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Cell0397__3

namespace GeneralCK.Certificates.ReflectionMidpointExtensionFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage025_part_03 {a z : ℝ} (ha : Bounds (7/40) (907/5000) a)
    (hz : Bounds (81/1000) (2033/25000) z) (h0 : a ≤ (891/5000:ℝ)) (h1 : ¬ (a ≤ (883/5000:ℝ))) (h5 : ¬ (a ≤ (887/5000:ℝ))) :
    0 < curvature a (a*z) := by
  by_cases h7 : a ≤ (889/5000:ℝ)
  · exact Cell0396.curvature_pos ⟨(le_of_lt (lt_of_not_ge h5)),h7⟩ hz
  · exact Cell0397.curvature_pos ⟨(le_of_lt (lt_of_not_ge h7)),h0⟩ hz

end GeneralCK.Certificates.ReflectionMidpointExtensionFamily



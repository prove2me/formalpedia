-- Prove2me | Definitions.hex_d4.hex_63.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage031__23_c07
-- name    : CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Coverage031__23_c07
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T14:14:06.947321+00:00
-- url     : https://prove2.me/theorems/d463b7c4-3a86-406c-a473-6491e794870e
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage031 (proof part of coverage053)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage031 (proof part of coverage053)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage031 (proof part of coverage053)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointExtensionFamily.Coverage031 (proof part of coverage053) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointExtensionFamily/Coverage031 (proof part of coverage053).lean)

import Definitions.hex_fa.hex_c5.Def_CK_GeneralCK_Certificates_Generated_MidpointExtensionFamily_Cell0837__3

namespace GeneralCK.Certificates.ReflectionMidpointExtensionFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage053_part_07 {a z : ℝ} (ha : Bounds (361/500) (999/1000) a)
    (hz : Bounds (2033/25000) (406621/5000000) z) (h0 : ¬ (a ≤ (17/20:ℝ))) (h4 : ¬ (a ≤ (93/100:ℝ))) (h6 : ¬ (a ≤ (97/100:ℝ))) :
    0 < curvature a (a*z) := by
  by_cases h7 : a ≤ (249/250:ℝ)
  · exact Cell0838.curvature_pos ⟨(le_of_lt (lt_of_not_ge h6)),h7⟩ hz
  · exact Cell0839.curvature_pos ⟨(le_of_lt (lt_of_not_ge h7)),ha.2⟩ hz

end GeneralCK.Certificates.ReflectionMidpointExtensionFamily



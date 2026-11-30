-- Prove2me | Definitions.hex_35.hex_c6.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage031__23_q10_c05
-- name    : CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage031__23_q10_c05
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T04:35:42.487982+00:00
-- url     : https://prove2.me/theorems/35c6d304-adc6-4609-8b92-e868eb5124a6
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage041)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage041)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage041)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointFamily.Coverage031 (proof part of coverage041) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointFamily/Coverage031 (proof part of coverage041).lean)

import Definitions.hex_c1.hex_33.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Cell0665__3

namespace GeneralCK.Certificates.ReflectionMidpointFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage041_part_05 {a z : ℝ} (ha : Bounds (64/125) (68/125) a)
    (hz : Bounds (1/1000) (1/100) z) (h0 : ¬ (a≤(66/125:ℝ))) (h8 : a≤(67/125:ℝ)) (h9 : ¬ (a≤(133/250:ℝ))) :
    0<curvature a (a*z) := by
  by_cases h11 : a≤(267/500:ℝ)
  · exact Cell0666.curvature_pos ⟨(le_of_lt (lt_of_not_ge h9)),h11⟩ hz
  · exact Cell0667.curvature_pos ⟨(le_of_lt (lt_of_not_ge h11)),h8⟩ hz

end GeneralCK.Certificates.ReflectionMidpointFamily



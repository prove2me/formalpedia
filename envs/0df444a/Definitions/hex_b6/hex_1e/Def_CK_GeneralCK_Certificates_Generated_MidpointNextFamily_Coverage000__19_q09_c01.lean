-- Prove2me | Definitions.hex_b6.hex_1e.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage000__19_q09_c01
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage000__19_q09_c01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T02:41:20.553149+00:00
-- url     : https://prove2.me/theorems/b61e478e-cfab-486b-8e53-51c185b2b01b
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage009)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage009)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage009)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage009) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage000 (proof part of coverage009).lean)

import Definitions.hex_1b.hex_66.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0144__3
import Definitions.hex_b0.hex_e1.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0147__4

namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage009_part_01 {a z : ℝ} (ha : Bounds (447/2500) (91/500) a)
    (hz : Bounds (1/100) (1/20) z) (h0 : a≤(451/2500:ℝ)) (h1 : a≤(449/2500:ℝ)) (h2 : ¬ (a≤(112/625:ℝ))) :
    0<curvature a (a*z) := by
  by_cases h4 : a≤(897/5000:ℝ)
  · exact Cell0146.curvature_pos ⟨(le_of_lt (lt_of_not_ge h2)),h4⟩ hz
  · exact Cell0147.curvature_pos ⟨(le_of_lt (lt_of_not_ge h4)),h1⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextFamily



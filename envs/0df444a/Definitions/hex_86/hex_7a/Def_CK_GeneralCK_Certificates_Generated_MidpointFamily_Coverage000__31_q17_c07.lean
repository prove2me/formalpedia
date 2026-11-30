-- Prove2me | Definitions.hex_86.hex_7a.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage000__31_q17_c07
-- name    : CK_GeneralCK_Certificates_Generated_MidpointFamily_Coverage000__31_q17_c07
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T11:34:11.407517+00:00
-- url     : https://prove2.me/theorems/867ad515-d7f8-411a-9db5-3c3bfb523ecf
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage000 (proof part of coverage017)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage000 (proof part of coverage017)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointFamily.Coverage000 (proof part of coverage017)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointFamily.Coverage000 (proof part of coverage017) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointFamily/Coverage000 (proof part of coverage017).lean)

import Definitions.hex_38.hex_f5.Def_CK_GeneralCK_Certificates_Generated_MidpointFamily_Cell0286__4

namespace GeneralCK.Certificates.ReflectionMidpointFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage017_part_07 {a z : ℝ} (ha : Bounds (211/1000) (219/1000) a)
    (hz : Bounds (1/1000) (1/100) z) (h0 : ¬ (a≤(43/200:ℝ))) (h8 : ¬ (a≤(217/1000:ℝ))) (h12 : ¬ (a≤(109/500:ℝ))) :
    0<curvature a (a*z) := by
  by_cases h14 : a≤(437/2000:ℝ)
  · exact Cell0286.curvature_pos ⟨(le_of_lt (lt_of_not_ge h12)),h14⟩ hz
  · exact Cell0287.curvature_pos ⟨(le_of_lt (lt_of_not_ge h14)),ha.2⟩ hz

end GeneralCK.Certificates.ReflectionMidpointFamily



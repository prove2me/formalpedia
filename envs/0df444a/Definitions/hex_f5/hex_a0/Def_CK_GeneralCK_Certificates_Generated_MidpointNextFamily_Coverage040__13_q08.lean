-- Prove2me | Definitions.hex_f5.hex_a0.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T02:46:58.53437+00:00
-- url     : https://prove2.me/theorems/f5a014b7-4904-49f1-9b55-cc03ec4b133b
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (+12 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage041, GeneralCK.Certi…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (+12 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage041, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage042, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage043, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage044, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage045, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage046, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage047, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage048, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage049, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage050, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage051, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage052) (piece 9 of 13)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (+12 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage041, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage042, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage043, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage044, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage045, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage046, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage047, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage048, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage049, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage050, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage051, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage052) (piece 9 of 13)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (+12 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage041, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage042, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage043, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage044, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage045, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage046, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage047, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage048, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage049, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage050, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage051, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage052) (piece 9 of 13) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage040 (+12 modules: GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage041, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage042, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage043, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage044, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage045, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage046, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage047, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage048, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage049, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage050, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage051, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage052) (piece 9 of 13).lean)

import Definitions.hex_65.hex_6a.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q07
import Definitions.hex_27.hex_69.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c00
import Definitions.hex_e0.hex_14.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c01
import Definitions.hex_ff.hex_1b.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c02
import Definitions.hex_81.hex_48.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c03
import Definitions.hex_76.hex_f6.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c04
import Definitions.hex_79.hex_7d.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c05
import Definitions.hex_a7.hex_c2.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c06
import Definitions.hex_68.hex_f8.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q08_c07

-- ===== source module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage048 =====
section
namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000
theorem coverage048 {a z : ℝ} (ha : Bounds (92/125) (96/125) a)
    (hz : Bounds (1/100) (1/20) z) : 0<curvature a (a*z) := by
  by_cases h0 : a≤(94/125:ℝ)
  · by_cases h1 : a≤(93/125:ℝ)
    · by_cases h2 : a≤(37/50:ℝ)
      · exact coverage048_part_00 ha hz h0 h1 h2
      · exact coverage048_part_01 ha hz h0 h1 h2
    · by_cases h5 : a≤(187/250:ℝ)
      · exact coverage048_part_02 ha hz h0 h1 h5
      · exact coverage048_part_03 ha hz h0 h1 h5
  · by_cases h8 : a≤(19/25:ℝ)
    · by_cases h9 : a≤(189/250:ℝ)
      · exact coverage048_part_04 ha hz h0 h8 h9
      · exact coverage048_part_05 ha hz h0 h8 h9
    · by_cases h12 : a≤(191/250:ℝ)
      · exact coverage048_part_06 ha hz h0 h8 h12
      · exact coverage048_part_07 ha hz h0 h8 h12
end GeneralCK.Certificates.ReflectionMidpointNextFamily

end



-- Prove2me | Definitions.hex_74.hex_00.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T21:26:57.512746+00:00
-- url     : https://prove2.me/theorems/740058d7-45b0-482c-8ec6-4ad5349ca845
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (+12 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage041, GeneralCK.Certi…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (+12 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage041, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage042, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage043, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage044, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage045, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage046, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage047, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage048, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage049, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage050, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage051, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage052) (piece 3 of 13)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (+12 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage041, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage042, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage043, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage044, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage045, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage046, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage047, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage048, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage049, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage050, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage051, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage052) (piece 3 of 13)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage040 (+12 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage041, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage042, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage043, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage044, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage045, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage046, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage047, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage048, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage049, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage050, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage051, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage052) (piece 3 of 13) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage040 (+12 modules: GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage041, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage042, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage043, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage044, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage045, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage046, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage047, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage048, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage049, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage050, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage051, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage052) (piece 3 of 13).lean)

import Definitions.hex_81.hex_96.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q01
import Definitions.hex_95.hex_eb.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02_c00
import Definitions.hex_b2.hex_07.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02_c01
import Definitions.hex_51.hex_34.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02_c02
import Definitions.hex_e7.hex_4f.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02_c03
import Definitions.hex_61.hex_0a.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02_c04
import Definitions.hex_9e.hex_35.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02_c05
import Definitions.hex_4c.hex_65.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02_c06
import Definitions.hex_46.hex_54.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage040__13_q02_c07

-- ===== source module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage042 =====
section
namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000
theorem coverage042 {a z : ℝ} (ha : Bounds (68/125) (72/125) a)
    (hz : Bounds (1/100) (1/20) z) : 0<curvature a (a*z) := by
  by_cases h0 : a≤(14/25:ℝ)
  · by_cases h1 : a≤(69/125:ℝ)
    · by_cases h2 : a≤(137/250:ℝ)
      · exact coverage042_part_00 ha hz h0 h1 h2
      · exact coverage042_part_01 ha hz h0 h1 h2
    · by_cases h5 : a≤(139/250:ℝ)
      · exact coverage042_part_02 ha hz h0 h1 h5
      · exact coverage042_part_03 ha hz h0 h1 h5
  · by_cases h8 : a≤(71/125:ℝ)
    · by_cases h9 : a≤(141/250:ℝ)
      · exact coverage042_part_04 ha hz h0 h8 h9
      · exact coverage042_part_05 ha hz h0 h8 h9
    · by_cases h12 : a≤(143/250:ℝ)
      · exact coverage042_part_06 ha hz h0 h8 h12
      · exact coverage042_part_07 ha hz h0 h8 h12
end GeneralCK.Certificates.ReflectionMidpointNextFamily

end



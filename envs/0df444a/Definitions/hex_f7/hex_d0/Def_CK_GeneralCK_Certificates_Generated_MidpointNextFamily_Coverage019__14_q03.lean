-- Prove2me | Definitions.hex_f7.hex_d0.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q03
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T21:28:16.353895+00:00
-- url     : https://prove2.me/theorems/f7d010fa-4c75-4f43-9f30-36277477b74b
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage019 (+13 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage020, GeneralCK.Certi…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage019 (+13 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage020, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage021, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage022, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage023, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage024, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage025, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage026, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage027, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage028, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage029, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage030, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage031, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage032) (piece 4 of 14)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage019 (+13 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage020, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage021, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage022, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage023, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage024, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage025, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage026, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage027, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage028, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage029, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage030, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage031, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage032) (piece 4 of 14)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage019 (+13 modules: GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage020, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage021, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage022, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage023, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage024, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage025, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage026, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage027, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage028, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage029, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage030, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage031, GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage032) (piece 4 of 14) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage019 (+13 modules: GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage020, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage021, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage022, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage023, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage024, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage025, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage026, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage027, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage028, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage029, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage030, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage031, GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage032) (piece 4 of 14).lean)

import Definitions.hex_bb.hex_5c.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q02
import Definitions.hex_6a.hex_16.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q03_c00
import Definitions.hex_ed.hex_24.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q03_c01
import Definitions.hex_37.hex_bf.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q03_c02
import Definitions.hex_50.hex_04.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q03_c03
import Definitions.hex_db.hex_05.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q03_c04
import Definitions.hex_54.hex_e4.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q03_c05
import Definitions.hex_c8.hex_51.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q03_c06
import Definitions.hex_ac.hex_bc.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage019__14_q03_c07

-- ===== source module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage022 =====
section
namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000
theorem coverage022 {a z : ℝ} (ha : Bounds (251/1000) (259/1000) a)
    (hz : Bounds (1/100) (1/20) z) : 0<curvature a (a*z) := by
  by_cases h0 : a≤(51/200:ℝ)
  · by_cases h1 : a≤(253/1000:ℝ)
    · by_cases h2 : a≤(63/250:ℝ)
      · exact coverage022_part_00 ha hz h0 h1 h2
      · exact coverage022_part_01 ha hz h0 h1 h2
    · by_cases h5 : a≤(127/500:ℝ)
      · exact coverage022_part_02 ha hz h0 h1 h5
      · exact coverage022_part_03 ha hz h0 h1 h5
  · by_cases h8 : a≤(257/1000:ℝ)
    · by_cases h9 : a≤(32/125:ℝ)
      · exact coverage022_part_04 ha hz h0 h8 h9
      · exact coverage022_part_05 ha hz h0 h8 h9
    · by_cases h12 : a≤(129/500:ℝ)
      · exact coverage022_part_06 ha hz h0 h8 h12
      · exact coverage022_part_07 ha hz h0 h8 h12
end GeneralCK.Certificates.ReflectionMidpointNextFamily

end



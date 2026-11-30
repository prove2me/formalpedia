-- Prove2me | Definitions.hex_c4.hex_e1.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q05
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q05
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T03:15:30.735936+00:00
-- url     : https://prove2.me/theorems/c4e13727-3781-4a39-ab58-44329a7d4f61
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage016 (+7 modules: GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage017, GeneralC…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage016 (+7 modules: GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage017, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage018, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage019, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage020, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage021, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage022, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage023) (piece 6 of 8)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage016 (+7 modules: GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage017, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage018, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage019, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage020, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage021, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage022, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage023) (piece 6 of 8)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage016 (+7 modules: GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage017, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage018, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage019, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage020, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage021, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage022, GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage023) (piece 6 of 8) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage016 (+7 modules: GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage017, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage018, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage019, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage020, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage021, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage022, GeneralCK/Certificates/Generated/MidpointNextBandFamily/Coverage023) (piece 6 of 8).lean)

import Definitions.hex_d1.hex_40.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q04
import Definitions.hex_4f.hex_9c.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q05_c00
import Definitions.hex_0b.hex_48.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q05_c01
import Definitions.hex_fc.hex_5b.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q05_c02
import Definitions.hex_a6.hex_e1.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q05_c03
import Definitions.hex_de.hex_eb.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q05_c04
import Definitions.hex_c5.hex_a7.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q05_c05
import Definitions.hex_cf.hex_b0.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q05_c06
import Definitions.hex_4c.hex_8b.Def_CK_GeneralCK_Certificates_Generated_MidpointNextBandFamily_Coverage016__8_q05_c07

-- ===== source module GeneralCK.Certificates.Generated.MidpointNextBandFamily.Coverage021 =====
section
namespace GeneralCK.Certificates.ReflectionMidpointNextBandFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000
theorem coverage021 {a z : ℝ} (ha : Bounds (393/1000) (141/250) a)
    (hz : Bounds (406621/5000000) (17/200) z) : 0 < curvature a (a*z) := by
  by_cases h0 : a ≤ (459/1000:ℝ)
  · by_cases h1 : a ≤ (423/1000:ℝ)
    · by_cases h2 : a ≤ (407/1000:ℝ)
      · exact coverage021_part_00 ha hz h0 h1 h2
      · exact coverage021_part_01 ha hz h0 h1 h2
    · by_cases h5 : a ≤ (11/25:ℝ)
      · exact coverage021_part_02 ha hz h0 h1 h5
      · exact coverage021_part_03 ha hz h0 h1 h5
  · by_cases h8 : a ≤ (253/500:ℝ)
    · by_cases h9 : a ≤ (481/1000:ℝ)
      · exact coverage021_part_04 ha hz h0 h8 h9
      · exact coverage021_part_05 ha hz h0 h8 h9
    · by_cases h12 : a ≤ (267/500:ℝ)
      · exact coverage021_part_06 ha hz h0 h8 h12
      · exact coverage021_part_07 ha hz h0 h8 h12
end GeneralCK.Certificates.ReflectionMidpointNextBandFamily

end



-- Prove2me | Definitions.hex_15.hex_58.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage000__19_c05
-- name    : CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Coverage000__19_c05
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T14:15:17.958988+00:00
-- url     : https://prove2.me/theorems/155883e1-3b68-4a8e-bf9d-9f58505eabf3
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage018)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage018)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage018)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.MidpointNextFamily.Coverage000 (proof part of coverage018) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/MidpointNextFamily/Coverage000 (proof part of coverage018).lean)

import Definitions.hex_94.hex_de.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0296__3
import Definitions.hex_e0.hex_1e.Def_CK_GeneralCK_Certificates_Generated_MidpointNextFamily_Cell0299__3

namespace GeneralCK.Certificates.ReflectionMidpointNextFamily
open GeneralCK.Reflection GeneralCK.Certificates.Reflection
set_option maxRecDepth 10000

theorem coverage018_part_05 {a z : ℝ} (ha : Bounds (219/1000) (227/1000) a)
    (hz : Bounds (1/100) (1/20) z) (h0 : ¬ (a≤(223/1000:ℝ))) (h8 : a≤(9/40:ℝ)) (h9 : ¬ (a≤(28/125:ℝ))) :
    0<curvature a (a*z) := by
  by_cases h11 : a≤(449/2000:ℝ)
  · exact Cell0298.curvature_pos ⟨(le_of_lt (lt_of_not_ge h9)),h11⟩ hz
  · exact Cell0299.curvature_pos ⟨(le_of_lt (lt_of_not_ge h11)),h8⟩ hz

end GeneralCK.Certificates.ReflectionMidpointNextFamily



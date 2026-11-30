-- Prove2me | Definitions.hex_76.hex_28.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_v052
-- name    : CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_v052
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T21:52:02.483507+00:00
-- url     : https://prove2.me/theorems/76287059-2849-4d1e-9eb3-aab20a381992
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.DoubleCapMiddleAggregation (proof segment of doubleCapHighResidual_middle)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.DoubleCapMiddleAggregation (proof segment of doubleCapHighResidual_middle)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.DoubleCapMiddleAggregation (proof segment of doubleCapHighResidual_middle)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.DoubleCapMiddleAggregation (proof segment of doubleCapHighResidual_middle) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/DoubleCapMiddleAggregation (proof segment of doubleCapHighResidual_middle).lean)

import Definitions.hex_13.hex_76.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddle_Cell0423__5
import Definitions.hex_28.hex_80.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddle_Cell0428__5
import Definitions.hex_e1.hex_f2.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddle_Cell0433__5
namespace GeneralCK.Certificates.DoubleCapMiddle
open GeneralCK
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem doubleCapHighResidual_middle_v052 (m : ℝ) (hL : 503/1280 ≤ m) (hU : m ≤ 1009/2560) : 0 ≤ doubleCapHighResidual m := by
  by_cases hc416 : m ≤ 8051/20480
  · exact Cell0426.accepted_cell m (by linarith [hL]) hc416
  ·
    by_cases hc417 : m ≤ 4027/10240
    · exact Cell0427.accepted_cell m (by linarith [(lt_of_not_ge hc416).le]) hc417
    ·
      by_cases hc418 : m ≤ 8057/20480
      · exact Cell0428.accepted_cell m (by linarith [(lt_of_not_ge hc417).le]) hc418
      ·
        by_cases hc419 : m ≤ 403/1024
        · exact Cell0429.accepted_cell m (by linarith [(lt_of_not_ge hc418).le]) hc419
        ·
          by_cases hc420 : m ≤ 8063/20480
          · exact Cell0430.accepted_cell m (by linarith [(lt_of_not_ge hc419).le]) hc420
          ·
            by_cases hc421 : m ≤ 4033/10240
            · exact Cell0431.accepted_cell m (by linarith [(lt_of_not_ge hc420).le]) hc421
            ·
              by_cases hc422 : m ≤ 8069/20480
              · exact Cell0432.accepted_cell m (by linarith [(lt_of_not_ge hc421).le]) hc422
              ·
                exact Cell0433.accepted_cell m (by linarith [(lt_of_not_ge hc422).le]) hU

end GeneralCK.Certificates.DoubleCapMiddle



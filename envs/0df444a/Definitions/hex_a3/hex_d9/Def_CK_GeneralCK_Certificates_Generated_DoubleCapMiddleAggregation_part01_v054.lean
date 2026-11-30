-- Prove2me | Definitions.hex_a3.hex_d9.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_v054
-- name    : CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_v054
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T22:04:07.891655+00:00
-- url     : https://prove2.me/theorems/a3d98b44-5d10-4e71-a609-7efb69da657f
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

import Definitions.hex_cb.hex_d3.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddle_Cell0442__5
import Definitions.hex_d8.hex_ad.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddle_Cell0447__4
namespace GeneralCK.Certificates.DoubleCapMiddle
open GeneralCK
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem doubleCapHighResidual_middle_v054 (m : ℝ) (hL : 253/640 ≤ m) (hU : m ≤ 203/512) : 0 ≤ doubleCapHighResidual m := by
  by_cases hc432 : m ≤ 8099/20480
  · exact Cell0442.accepted_cell m (by linarith [hL]) hc432
  ·
    by_cases hc433 : m ≤ 4051/10240
    · exact Cell0443.accepted_cell m (by linarith [(lt_of_not_ge hc432).le]) hc433
    ·
      by_cases hc434 : m ≤ 1621/4096
      · exact Cell0444.accepted_cell m (by linarith [(lt_of_not_ge hc433).le]) hc434
      ·
        by_cases hc435 : m ≤ 2027/5120
        · exact Cell0445.accepted_cell m (by linarith [(lt_of_not_ge hc434).le]) hc435
        ·
          by_cases hc436 : m ≤ 8111/20480
          · exact Cell0446.accepted_cell m (by linarith [(lt_of_not_ge hc435).le]) hc436
          ·
            by_cases hc437 : m ≤ 4057/10240
            · exact Cell0447.accepted_cell m (by linarith [(lt_of_not_ge hc436).le]) hc437
            ·
              by_cases hc438 : m ≤ 8117/20480
              · exact Cell0448.accepted_cell m (by linarith [(lt_of_not_ge hc437).le]) hc438
              ·
                exact Cell0449.accepted_cell m (by linarith [(lt_of_not_ge hc438).le]) hU

end GeneralCK.Certificates.DoubleCapMiddle



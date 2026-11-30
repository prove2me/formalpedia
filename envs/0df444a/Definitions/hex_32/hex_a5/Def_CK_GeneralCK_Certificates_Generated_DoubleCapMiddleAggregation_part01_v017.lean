-- Prove2me | Definitions.hex_32.hex_a5.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_v017
-- name    : CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_v017
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T22:36:44.113987+00:00
-- url     : https://prove2.me/theorems/32a53141-6109-494f-9332-2e85cde29bf6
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

import Definitions.hex_e9.hex_15.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddle_Cell0146__3
import Definitions.hex_af.hex_9e.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddle_Cell0149__5
namespace GeneralCK.Certificates.DoubleCapMiddle
open GeneralCK
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem doubleCapHighResidual_middle_v017 (m : ℝ) (hL : 337/1024 ≤ m) (hU : m ≤ 1709/5120) : 0 ≤ doubleCapHighResidual m := by
  by_cases hc136 : m ≤ 211/640
  · exact Cell0146.accepted_cell m (by linarith [hL]) hc136
  ·
    by_cases hc137 : m ≤ 1691/5120
    · exact Cell0147.accepted_cell m (by linarith [(lt_of_not_ge hc136).le]) hc137
    ·
      by_cases hc138 : m ≤ 847/2560
      · exact Cell0148.accepted_cell m (by linarith [(lt_of_not_ge hc137).le]) hc138
      ·
        by_cases hc139 : m ≤ 1697/5120
        · exact Cell0149.accepted_cell m (by linarith [(lt_of_not_ge hc138).le]) hc139
        ·
          by_cases hc140 : m ≤ 85/256
          · exact Cell0150.accepted_cell m (by linarith [(lt_of_not_ge hc139).le]) hc140
          ·
            by_cases hc141 : m ≤ 1703/5120
            · exact Cell0151.accepted_cell m (by linarith [(lt_of_not_ge hc140).le]) hc141
            ·
              by_cases hc142 : m ≤ 853/2560
              · exact Cell0152.accepted_cell m (by linarith [(lt_of_not_ge hc141).le]) hc142
              ·
                exact Cell0153.accepted_cell m (by linarith [(lt_of_not_ge hc142).le]) hU

end GeneralCK.Certificates.DoubleCapMiddle



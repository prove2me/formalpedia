-- Prove2me | Definitions.hex_22.hex_0f.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_v048
-- name    : CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_v048
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T22:02:51.040257+00:00
-- url     : https://prove2.me/theorems/220f644e-e919-406b-9168-1d22010b801c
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

import Definitions.hex_bd.hex_34.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddle_Cell0391__4
import Definitions.hex_6e.hex_80.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddle_Cell0395__5
import Definitions.hex_a6.hex_b3.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddle_Cell0400__4
namespace GeneralCK.Certificates.DoubleCapMiddle
open GeneralCK
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem doubleCapHighResidual_middle_v048 (m : ℝ) (hL : 497/1280 ≤ m) (hU : m ≤ 997/2560) : 0 ≤ doubleCapHighResidual m := by
  by_cases hc384 : m ≤ 1591/4096
  · exact Cell0394.accepted_cell m (by linarith [hL]) hc384
  ·
    by_cases hc385 : m ≤ 3979/10240
    · exact Cell0395.accepted_cell m (by linarith [(lt_of_not_ge hc384).le]) hc385
    ·
      by_cases hc386 : m ≤ 7961/20480
      · exact Cell0396.accepted_cell m (by linarith [(lt_of_not_ge hc385).le]) hc386
      ·
        by_cases hc387 : m ≤ 1991/5120
        · exact Cell0397.accepted_cell m (by linarith [(lt_of_not_ge hc386).le]) hc387
        ·
          by_cases hc388 : m ≤ 7967/20480
          · exact Cell0398.accepted_cell m (by linarith [(lt_of_not_ge hc387).le]) hc388
          ·
            by_cases hc389 : m ≤ 797/2048
            · exact Cell0399.accepted_cell m (by linarith [(lt_of_not_ge hc388).le]) hc389
            ·
              by_cases hc390 : m ≤ 7973/20480
              · exact Cell0400.accepted_cell m (by linarith [(lt_of_not_ge hc389).le]) hc390
              ·
                exact Cell0401.accepted_cell m (by linarith [(lt_of_not_ge hc390).le]) hU

end GeneralCK.Certificates.DoubleCapMiddle



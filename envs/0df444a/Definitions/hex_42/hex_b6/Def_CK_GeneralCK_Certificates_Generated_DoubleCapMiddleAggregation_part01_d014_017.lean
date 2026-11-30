-- Prove2me | Definitions.hex_42.hex_b6.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_d014_017
-- name    : CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_d014_017
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T01:19:38.024813+00:00
-- url     : https://prove2.me/theorems/42b6abf0-6b09-4b77-99a6-e8718ef8f82f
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

import Definitions.hex_49.hex_ce.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_v014
import Definitions.hex_58.hex_55.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_d015_017
namespace GeneralCK.Certificates.DoubleCapMiddle
open GeneralCK
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem doubleCapHighResidual_middle_d014_017 (m : ℝ) (hL : 1613/5120 ≤ m) (hU : m ≤ 337/1024) : 0 ≤ doubleCapHighResidual m := by
  by_cases h : m ≤ 1637/5120
  · exact doubleCapHighResidual_middle_v014 m hL h
  · exact doubleCapHighResidual_middle_d015_017 m (lt_of_not_ge h).le hU

end GeneralCK.Certificates.DoubleCapMiddle



-- Prove2me | Definitions.hex_42.hex_5d.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_d055_059
-- name    : CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_d055_059
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T00:58:42.264828+00:00
-- url     : https://prove2.me/theorems/425d5739-1377-4cc3-b0cb-9c5d77a7b3c1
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

import Definitions.hex_84.hex_4c.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_d055_057
import Definitions.hex_b2.hex_2a.Def_CK_GeneralCK_Certificates_Generated_DoubleCapMiddleAggregation_part01_d057_059
namespace GeneralCK.Certificates.DoubleCapMiddle
open GeneralCK
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem doubleCapHighResidual_middle_d055_059 (m : ℝ) (hL : 203/512 ≤ m) (hU : m ≤ 2/5) : 0 ≤ doubleCapHighResidual m := by
  by_cases h : m ≤ 1021/2560
  · exact doubleCapHighResidual_middle_d055_057 m hL h
  · exact doubleCapHighResidual_middle_d057_059 m (lt_of_not_ge h).le hU

end GeneralCK.Certificates.DoubleCapMiddle



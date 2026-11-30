-- Prove2me | Definitions.hex_a4.hex_26.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_All_q00_blk1
-- name    : CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_All_q00_blk1
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T07:14:36.383975+00:00
-- url     : https://prove2.me/theorems/a426bd19-0e74-4896-9145-6cf2a17ebb9b
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.DoubleCapHighMiddleDerivative.All (proof part: 32-cell block)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.DoubleCapHighMiddleDerivative.All (proof part: 32-cell block)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.DoubleCapHighMiddleDerivative.All (proof part: 32-cell block)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.DoubleCapHighMiddleDerivative.All (proof part: 32-cell block) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/DoubleCapHighMiddleDerivative/All (proof part: 32-cell block).lean)

import Definitions.hex_ff.hex_73.Def_CK_GeneralCK_PureGapDoubleCapHighMiddleDerivativeValueAdapter
import Definitions.hex_e7.hex_bb.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell030__3
import Definitions.hex_2f.hex_32.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell033__4
import Definitions.hex_17.hex_56.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell037__4
import Definitions.hex_52.hex_a9.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell041__4
import Definitions.hex_ce.hex_2d.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell045__5
import Definitions.hex_d9.hex_d5.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell050__4
import Definitions.hex_c1.hex_ea.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell054__4
import Definitions.hex_7b.hex_9f.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell058__3
import Definitions.hex_b6.hex_65.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell061__5

namespace GeneralCK.Certificates.DoubleCapHighMiddleDerivative
open GeneralCK
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem cells_blk_1 : ∀ i : Fin 256, i.val / 32 = 1 →
    DoubleCapBridgeDerivativeCellCertificate i
      doubleCapBridgeDerivativeExpression := by
  intro i h
  fin_cases i
  all_goals first | (exfalso; revert h; decide) | skip
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell032.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell033.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell034.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell035.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell036.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell037.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell038.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell039.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell040.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell041.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell042.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell043.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell044.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell045.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell046.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell047.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell048.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell049.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell050.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell051.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell052.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell053.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell054.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell055.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell056.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell057.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell058.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell059.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell060.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell061.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell062.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell063.acceptedCell

end GeneralCK.Certificates.DoubleCapHighMiddleDerivative



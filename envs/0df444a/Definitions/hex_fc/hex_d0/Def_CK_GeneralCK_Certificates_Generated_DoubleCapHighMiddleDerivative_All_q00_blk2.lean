-- Prove2me | Definitions.hex_fc.hex_d0.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_All_q00_blk2
-- name    : CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_All_q00_blk2
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T07:17:56.053913+00:00
-- url     : https://prove2.me/theorems/fcd0c901-2137-4219-a050-1415765f6616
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
import Definitions.hex_b6.hex_65.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell061__5
import Definitions.hex_0f.hex_9c.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell066__4
import Definitions.hex_5c.hex_e7.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell070__4
import Definitions.hex_51.hex_a4.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell074__4
import Definitions.hex_cf.hex_ed.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell078__4
import Definitions.hex_94.hex_9d.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell082__4
import Definitions.hex_57.hex_2a.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell086__4
import Definitions.hex_30.hex_83.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell090__5
import Definitions.hex_72.hex_78.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_Cell095__3

namespace GeneralCK.Certificates.DoubleCapHighMiddleDerivative
open GeneralCK
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem cells_blk_2 : ∀ i : Fin 256, i.val / 32 = 2 →
    DoubleCapBridgeDerivativeCellCertificate i
      doubleCapBridgeDerivativeExpression := by
  intro i h
  fin_cases i
  all_goals first | (exfalso; revert h; decide) | skip
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell064.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell065.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell066.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell067.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell068.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell069.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell070.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell071.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell072.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell073.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell074.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell075.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell076.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell077.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell078.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell079.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell080.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell081.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell082.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell083.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell084.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell085.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell086.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell087.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell088.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell089.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell090.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell091.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell092.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell093.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell094.acceptedCell
  · exact GeneralCK.Certificates.DoubleCapHighMiddleDerivative.Cell095.acceptedCell

end GeneralCK.Certificates.DoubleCapHighMiddleDerivative



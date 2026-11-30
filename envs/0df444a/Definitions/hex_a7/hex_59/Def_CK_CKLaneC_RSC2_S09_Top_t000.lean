-- Prove2me | Definitions.hex_a7.hex_59.Def_CK_CKLaneC_RSC2_S09_Top_t000
-- name    : CK_CKLaneC_RSC2_S09_Top_t000
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-10T10:21:34.745976+00:00
-- url     : https://prove2.me/theorems/a759ba9e-0770-4904-8280-11bc58f8d83d
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S09_Top (subtrees t_000)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S09_Top (subtrees t_000)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S09_Top (subtrees t_000)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S09_Top (subtrees t_000) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S09_Top (subtrees t_000).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_1c.hex_72.Def_CK_CKLaneC_RSC2_S09_0000
import Definitions.hex_2c.hex_46.Def_CK_CKLaneC_RSC2_S09_0001
import Definitions.hex_fd.hex_2c.Def_CK_CKLaneC_RSC2_S09_0002
import Definitions.hex_05.hex_2b.Def_CK_CKLaneC_RSC2_S09_0003
import Definitions.hex_a9.hex_05.Def_CK_CKLaneC_RSC2_S09_0004
import Definitions.hex_dc.hex_e8.Def_CK_CKLaneC_RSC2_S09_0005

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S09_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S09_Top
open CKLaneC.RSCell

theorem t_000 : RegionPosI 288230376151711744 576460752303423488 0 9223372036854775808 2305843009213693952 3458764513820540928 :=
  (RegionPosI.split_t 4611686018427387904 (RegionPosI.split_b 432345564227567616 (RegionPosI.split_b 360287970189639680 CKLaneC.RSC2.S09_0000.region CKLaneC.RSC2.S09_0001.region) CKLaneC.RSC2.S09_0002.region) (RegionPosI.split_b 432345564227567616 (RegionPosI.split_b 360287970189639680 CKLaneC.RSC2.S09_0003.region CKLaneC.RSC2.S09_0004.region) CKLaneC.RSC2.S09_0005.region))

end CKLaneC.RSC2.S09_Top



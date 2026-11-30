-- Prove2me | Definitions.hex_2c.hex_76.Def_CK_CKLaneC_RSC2_S07_Top_t006_t002
-- name    : CK_CKLaneC_RSC2_S07_Top_t006_t002
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T05:15:57.42317+00:00
-- url     : https://prove2.me/theorems/2c7675d5-6a31-405b-b3b1-c16afca0916f
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S07_Top (subtrees t_006_002)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S07_Top (subtrees t_006_002)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S07_Top (subtrees t_006_002)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S07_Top (subtrees t_006_002) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S07_Top (subtrees t_006_002).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_37.hex_63.Def_CK_CKLaneC_RSC2_S07_0025
import Definitions.hex_4f.hex_b3.Def_CK_CKLaneC_RSC2_S07_0026

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S07_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S07_Top
open CKLaneC.RSCell

theorem t_006_002 : RegionPosI 72057594037927936 108086391056891904 13835058055282163712 18446744073709551616 3458764513820540928 4611686018427387904 :=
  (RegionPosI.split_b 90071992547409920 CKLaneC.RSC2.S07_0025.region CKLaneC.RSC2.S07_0026.region)

end CKLaneC.RSC2.S07_Top



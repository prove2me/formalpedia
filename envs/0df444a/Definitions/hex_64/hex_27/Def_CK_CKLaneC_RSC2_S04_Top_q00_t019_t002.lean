-- Prove2me | Definitions.hex_64.hex_27.Def_CK_CKLaneC_RSC2_S04_Top_q00_t019_t002
-- name    : CK_CKLaneC_RSC2_S04_Top_q00_t019_t002
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T02:22:56.806766+00:00
-- url     : https://prove2.me/theorems/6427ef49-fe10-420b-8c83-dedfc6fe1b10
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S04_Top (subtrees t_019_002)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S04_Top (subtrees t_019_002)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S04_Top (subtrees t_019_002)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S04_Top (subtrees t_019_002) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S04_Top (subtrees t_019_002).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_d7.hex_2b.Def_CK_CKLaneC_RSC2_S04_0069
import Definitions.hex_84.hex_be.Def_CK_CKLaneC_RSC2_S04_0070

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S04_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S04_Top
open CKLaneC.RSCell

theorem t_019_002 : RegionPosI 11258999068426240 13510798882111488 9223372036854775808 13835058055282163712 4611686018427387904 6917529027641081856 :=
  (RegionPosI.split_s 5764607523034234880 CKLaneC.RSC2.S04_0069.region CKLaneC.RSC2.S04_0070.region)

end CKLaneC.RSC2.S04_Top



-- Prove2me | Definitions.hex_54.hex_96.Def_CK_CKLaneC_RSC2_S05_Top_q00_t035_t002
-- name    : CK_CKLaneC_RSC2_S05_Top_q00_t035_t002
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T20:56:08.435245+00:00
-- url     : https://prove2.me/theorems/5496247d-d6e8-40d3-9606-57b7408a8189
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S05_Top (subtrees t_035_002)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S05_Top (subtrees t_035_002)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S05_Top (subtrees t_035_002)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S05_Top (subtrees t_035_002) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S05_Top (subtrees t_035_002).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_b5.hex_e5.Def_CK_CKLaneC_RSC2_S05_0117
import Definitions.hex_c2.hex_b5.Def_CK_CKLaneC_RSC2_S05_0118

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S05_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S05_Top
open CKLaneC.RSCell

theorem t_035_002 : RegionPosI 27021597764222976 36028797018963968 0 4611686018427387904 13835058055282163712 18446744073709551616 :=
  (RegionPosI.split_b 31525197391593472 CKLaneC.RSC2.S05_0117.region CKLaneC.RSC2.S05_0118.region)

end CKLaneC.RSC2.S05_Top



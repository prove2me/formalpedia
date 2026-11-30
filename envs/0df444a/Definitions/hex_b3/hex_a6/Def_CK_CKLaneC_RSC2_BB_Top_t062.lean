-- Prove2me | Definitions.hex_b3.hex_a6.Def_CK_CKLaneC_RSC2_BB_Top_t062
-- name    : CK_CKLaneC_RSC2_BB_Top_t062
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T01:09:12.985165+00:00
-- url     : https://prove2.me/theorems/b3a66842-e8e8-4a79-94b6-92cdecc67f2d
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BB_Top (subtrees t_062)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BB_Top (subtrees t_062)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BB_Top (subtrees t_062)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BB_Top (subtrees t_062) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BB_Top (subtrees t_062).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_3f.hex_0a.Def_CK_CKLaneC_RSC2_BB_0093
import Definitions.hex_e8.hex_ea.Def_CK_CKLaneC_RSC2_BB_0094
import Definitions.hex_5d.hex_06.Def_CK_CKLaneC_RSC2_BB_0095

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BB_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BB_Top
open CKLaneC.RSCell

theorem t_062 : RegionPosI 5188146770730811392 5764607523034234880 16140901064495857664 18446744073709551616 2305843009213693952 6341068275337658368 :=
  (RegionPosI.split_s 4323455642275676160 (RegionPosI.split_b 5476377146882523136 CKLaneC.RSC2.BB_0093.region CKLaneC.RSC2.BB_0094.region) CKLaneC.RSC2.BB_0095.region)

end CKLaneC.RSC2.BB_Top



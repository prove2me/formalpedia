-- Prove2me | Definitions.hex_36.hex_b1.Def_CK_CKLaneC_RSC2_S06_Top_t004
-- name    : CK_CKLaneC_RSC2_S06_Top_t004
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T19:13:23.493875+00:00
-- url     : https://prove2.me/theorems/36b1d084-792d-4999-8399-2c0683ac1b60
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S06_Top (subtrees t_004)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S06_Top (subtrees t_004)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S06_Top (subtrees t_004)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S06_Top (subtrees t_004) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S06_Top (subtrees t_004).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_61.hex_4b.Def_CK_CKLaneC_RSC2_S06_0014
import Definitions.hex_98.hex_df.Def_CK_CKLaneC_RSC2_S06_0015
import Definitions.hex_5c.hex_b1.Def_CK_CKLaneC_RSC2_S06_0016
import Definitions.hex_2a.hex_db.Def_CK_CKLaneC_RSC2_S06_0017
import Definitions.hex_02.hex_90.Def_CK_CKLaneC_RSC2_S06_0018
import Definitions.hex_01.hex_d3.Def_CK_CKLaneC_RSC2_S06_0019

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S06_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S06_Top
open CKLaneC.RSCell

theorem t_004 : RegionPosI 36028797018963968 72057594037927936 13835058055282163712 18446744073709551616 2305843009213693952 3458764513820540928 :=
  (RegionPosI.split_b 54043195528445952 (RegionPosI.split_b 45035996273704960 (RegionPosI.split_s 2882303761517117440 CKLaneC.RSC2.S06_0014.region CKLaneC.RSC2.S06_0015.region) (RegionPosI.split_s 2882303761517117440 CKLaneC.RSC2.S06_0016.region CKLaneC.RSC2.S06_0017.region)) (RegionPosI.split_s 2882303761517117440 CKLaneC.RSC2.S06_0018.region CKLaneC.RSC2.S06_0019.region))

end CKLaneC.RSC2.S06_Top



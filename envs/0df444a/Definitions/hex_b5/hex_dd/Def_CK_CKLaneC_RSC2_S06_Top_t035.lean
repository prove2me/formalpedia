-- Prove2me | Definitions.hex_b5.hex_dd.Def_CK_CKLaneC_RSC2_S06_Top_t035
-- name    : CK_CKLaneC_RSC2_S06_Top_t035
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T17:50:39.614926+00:00
-- url     : https://prove2.me/theorems/b5ddc5a4-5843-4150-8cf9-4c650f6b23a7
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S06_Top (subtrees t_035)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S06_Top (subtrees t_035)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S06_Top (subtrees t_035)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S06_Top (subtrees t_035) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S06_Top (subtrees t_035).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_b7.hex_44.Def_CK_CKLaneC_RSC2_S06_0106
import Definitions.hex_04.hex_54.Def_CK_CKLaneC_RSC2_S06_0107
import Definitions.hex_ce.hex_1e.Def_CK_CKLaneC_RSC2_S06_0108
import Definitions.hex_eb.hex_12.Def_CK_CKLaneC_RSC2_S06_0109
import Definitions.hex_21.hex_8a.Def_CK_CKLaneC_RSC2_S06_0110

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S06_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S06_Top
open CKLaneC.RSCell

theorem t_035 : RegionPosI 36028797018963968 72057594037927936 13835058055282163712 18446744073709551616 13835058055282163712 18446744073709551616 :=
  (RegionPosI.split_b 54043195528445952 (RegionPosI.split_b 45035996273704960 (RegionPosI.split_s 16140901064495857664 CKLaneC.RSC2.S06_0106.region CKLaneC.RSC2.S06_0107.region) CKLaneC.RSC2.S06_0108.region) (RegionPosI.split_b 63050394783186944 CKLaneC.RSC2.S06_0109.region CKLaneC.RSC2.S06_0110.region))

end CKLaneC.RSC2.S06_Top



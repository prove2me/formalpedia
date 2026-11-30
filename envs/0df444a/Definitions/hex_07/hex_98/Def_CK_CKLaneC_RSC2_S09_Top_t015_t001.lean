-- Prove2me | Definitions.hex_07.hex_98.Def_CK_CKLaneC_RSC2_S09_Top_t015_t001
-- name    : CK_CKLaneC_RSC2_S09_Top_t015_t001
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T19:50:53.196983+00:00
-- url     : https://prove2.me/theorems/07980b75-f547-4887-b553-8d21c75e1e9b
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S09_Top (subtrees t_015_001)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S09_Top (subtrees t_015_001)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S09_Top (subtrees t_015_001)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S09_Top (subtrees t_015_001) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S09_Top (subtrees t_015_001).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_23.hex_3f.Def_CK_CKLaneC_RSC2_S09_Top_t015_t000
import Definitions.hex_17.hex_d0.Def_CK_CKLaneC_RSC2_S09_0050

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S09_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S09_Top
open CKLaneC.RSCell

theorem t_015_001 : RegionPosI 288230376151711744 576460752303423488 9223372036854775808 13835058055282163712 9223372036854775808 13835058055282163712 :=
  (RegionPosI.split_b 432345564227567616 CKLaneC.RSC2.S09_Top.t_015_000 CKLaneC.RSC2.S09_0050.region)

end CKLaneC.RSC2.S09_Top



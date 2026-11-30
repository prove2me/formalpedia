-- Prove2me | Definitions.hex_c0.hex_c1.Def_CK_CKLaneC_RSC2_S09_Top_t001_t003
-- name    : CK_CKLaneC_RSC2_S09_Top_t001_t003
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T23:49:11.099001+00:00
-- url     : https://prove2.me/theorems/c0c1feed-c0a7-42fe-af93-654afc9bc6e7
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S09_Top (subtrees t_001_003)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S09_Top (subtrees t_001_003)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S09_Top (subtrees t_001_003)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S09_Top (subtrees t_001_003) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S09_Top (subtrees t_001_003).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_68.hex_9c.Def_CK_CKLaneC_RSC2_S09_Top_t001_t002
import Definitions.hex_ea.hex_1e.Def_CK_CKLaneC_RSC2_S09_0011

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S09_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S09_Top
open CKLaneC.RSCell

theorem t_001_003 : RegionPosI 288230376151711744 576460752303423488 13835058055282163712 18446744073709551616 2305843009213693952 3458764513820540928 :=
  (RegionPosI.split_b 432345564227567616 CKLaneC.RSC2.S09_Top.t_001_002 CKLaneC.RSC2.S09_0011.region)

end CKLaneC.RSC2.S09_Top



-- Prove2me | Definitions.hex_76.hex_55.Def_CK_CKLaneC_RSC2_S07_Top_t024_t002
-- name    : CK_CKLaneC_RSC2_S07_Top_t024_t002
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T09:19:21.973658+00:00
-- url     : https://prove2.me/theorems/7655504e-e532-4e0e-aafa-ef174c7d95ce
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S07_Top (subtrees t_024_002)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S07_Top (subtrees t_024_002)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S07_Top (subtrees t_024_002)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S07_Top (subtrees t_024_002) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S07_Top (subtrees t_024_002).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_65.hex_93.Def_CK_CKLaneC_RSC2_S07_Top_t024_t000
import Definitions.hex_15.hex_52.Def_CK_CKLaneC_RSC2_S07_Top_t024_t001

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S07_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S07_Top
open CKLaneC.RSCell

theorem t_024_002 : RegionPosI 72057594037927936 144115188075855872 9223372036854775808 13835058055282163712 13835058055282163712 18446744073709551616 :=
  (RegionPosI.split_b 108086391056891904 CKLaneC.RSC2.S07_Top.t_024_000 CKLaneC.RSC2.S07_Top.t_024_001)

end CKLaneC.RSC2.S07_Top



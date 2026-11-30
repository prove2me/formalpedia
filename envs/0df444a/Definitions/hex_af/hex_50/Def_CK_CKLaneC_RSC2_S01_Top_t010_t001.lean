-- Prove2me | Definitions.hex_af.hex_50.Def_CK_CKLaneC_RSC2_S01_Top_t010_t001
-- name    : CK_CKLaneC_RSC2_S01_Top_t010_t001
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T07:34:26.787459+00:00
-- url     : https://prove2.me/theorems/af50e2b9-88a7-4ce8-9916-b8a1c95a7da4
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_010_001)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_010_001)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_010_001)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_010_001) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_010_001).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_fc.hex_35.Def_CK_CKLaneC_RSC2_S01_Top_t010_t000
import Definitions.hex_02.hex_29.Def_CK_CKLaneC_RSC2_S01_0036

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_010_001 : RegionPosI 1688849860263936 2251799813685248 9223372036854775808 13835058055282163712 2305843009213693952 2882303761517117440 :=
  (RegionPosI.split_b 1970324836974592 CKLaneC.RSC2.S01_Top.t_010_000 CKLaneC.RSC2.S01_0036.region)

end CKLaneC.RSC2.S01_Top



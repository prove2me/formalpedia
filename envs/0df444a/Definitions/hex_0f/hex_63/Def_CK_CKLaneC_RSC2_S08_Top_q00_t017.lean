-- Prove2me | Definitions.hex_0f.hex_63.Def_CK_CKLaneC_RSC2_S08_Top_q00_t017
-- name    : CK_CKLaneC_RSC2_S08_Top_q00_t017
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T21:55:03.166109+00:00
-- url     : https://prove2.me/theorems/0f63a77b-835a-4e2d-8b8a-f93750e63b35
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S08_Top (subtrees t_017)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S08_Top (subtrees t_017)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S08_Top (subtrees t_017)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S08_Top (subtrees t_017) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S08_Top (subtrees t_017).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_68.hex_fe.Def_CK_CKLaneC_RSC2_S08_0061
import Definitions.hex_11.hex_f7.Def_CK_CKLaneC_RSC2_S08_0062
import Definitions.hex_2b.hex_8e.Def_CK_CKLaneC_RSC2_S08_0063
import Definitions.hex_21.hex_39.Def_CK_CKLaneC_RSC2_S08_0064
import Definitions.hex_63.hex_ab.Def_CK_CKLaneC_RSC2_S08_0065
import Definitions.hex_0f.hex_71.Def_CK_CKLaneC_RSC2_S08_0066

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S08_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S08_Top
open CKLaneC.RSCell

theorem t_017 : RegionPosI 144115188075855872 288230376151711744 0 9223372036854775808 13835058055282163712 18446744073709551616 :=
  (RegionPosI.split_t 4611686018427387904 (RegionPosI.split_b 216172782113783808 (RegionPosI.split_b 180143985094819840 CKLaneC.RSC2.S08_0061.region CKLaneC.RSC2.S08_0062.region) CKLaneC.RSC2.S08_0063.region) (RegionPosI.split_b 216172782113783808 (RegionPosI.split_b 180143985094819840 CKLaneC.RSC2.S08_0064.region CKLaneC.RSC2.S08_0065.region) CKLaneC.RSC2.S08_0066.region))

end CKLaneC.RSC2.S08_Top



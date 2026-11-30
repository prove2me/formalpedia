-- Prove2me | Definitions.hex_d8.hex_dc.Def_CK_CKLaneC_RSC2_S03_Top_t038_t001
-- name    : CK_CKLaneC_RSC2_S03_Top_t038_t001
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T17:23:09.702863+00:00
-- url     : https://prove2.me/theorems/d8dc7b63-b527-49fd-aa68-39eb4913f9ab
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S03_Top (subtrees t_038_001)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S03_Top (subtrees t_038_001)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S03_Top (subtrees t_038_001)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S03_Top (subtrees t_038_001) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S03_Top (subtrees t_038_001).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_9a.hex_9e.Def_CK_CKLaneC_RSC2_S03_0119
import Definitions.hex_46.hex_ef.Def_CK_CKLaneC_RSC2_S03_0120

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S03_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S03_Top
open CKLaneC.RSCell

theorem t_038_001 : RegionPosI 5629499534213120 6755399441055744 9223372036854775808 13835058055282163712 6917529027641081856 9223372036854775808 :=
  (RegionPosI.split_s 8070450532247928832 CKLaneC.RSC2.S03_0119.region CKLaneC.RSC2.S03_0120.region)

end CKLaneC.RSC2.S03_Top



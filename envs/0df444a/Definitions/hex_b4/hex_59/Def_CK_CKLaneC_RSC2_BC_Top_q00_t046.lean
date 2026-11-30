-- Prove2me | Definitions.hex_b4.hex_59.Def_CK_CKLaneC_RSC2_BC_Top_q00_t046
-- name    : CK_CKLaneC_RSC2_BC_Top_q00_t046
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T05:38:59.691596+00:00
-- url     : https://prove2.me/theorems/b45913d1-dd80-4b63-939a-0915459e050a
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BC_Top (subtrees t_046)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BC_Top (subtrees t_046)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BC_Top (subtrees t_046)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BC_Top (subtrees t_046) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BC_Top (subtrees t_046).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_15.hex_ab.Def_CK_CKLaneC_RSC2_BC_Top_q00_t044
import Definitions.hex_5b.hex_31.Def_CK_CKLaneC_RSC2_BC_Top_q00_t045

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BC_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BC_Top
open CKLaneC.RSCell

theorem t_046 : RegionPosI 6917529027641081856 8070450532247928832 13835058055282163712 18446744073709551616 2305843009213693952 10376293541461622784 :=
  (RegionPosI.split_s 6341068275337658368 CKLaneC.RSC2.BC_Top.t_044 CKLaneC.RSC2.BC_Top.t_045)

end CKLaneC.RSC2.BC_Top



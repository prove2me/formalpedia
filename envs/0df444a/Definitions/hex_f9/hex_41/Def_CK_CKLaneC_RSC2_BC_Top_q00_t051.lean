-- Prove2me | Definitions.hex_f9.hex_41.Def_CK_CKLaneC_RSC2_BC_Top_q00_t051
-- name    : CK_CKLaneC_RSC2_BC_Top_q00_t051
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T10:33:05.410744+00:00
-- url     : https://prove2.me/theorems/f94182f0-69c1-4840-a1a2-4c0aefab8951
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BC_Top (subtrees t_051)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BC_Top (subtrees t_051)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BC_Top (subtrees t_051)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BC_Top (subtrees t_051) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BC_Top (subtrees t_051).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_7b.hex_26.Def_CK_CKLaneC_RSC2_BC_0083
import Definitions.hex_ba.hex_ac.Def_CK_CKLaneC_RSC2_BC_0084
import Definitions.hex_01.hex_37.Def_CK_CKLaneC_RSC2_BC_0085

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BC_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BC_Top
open CKLaneC.RSCell

theorem t_051 : RegionPosI 6917529027641081856 8070450532247928832 9223372036854775808 11529215046068469760 17437937757178560512 18446744073709551616 :=
  (RegionPosI.split_b 7493989779944505344 CKLaneC.RSC2.BC_0083.region (RegionPosI.split_s 17942340915444056064 CKLaneC.RSC2.BC_0084.region CKLaneC.RSC2.BC_0085.region))

end CKLaneC.RSC2.BC_Top



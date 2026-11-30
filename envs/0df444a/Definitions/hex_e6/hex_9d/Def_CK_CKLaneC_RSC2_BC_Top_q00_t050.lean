-- Prove2me | Definitions.hex_e6.hex_9d.Def_CK_CKLaneC_RSC2_BC_Top_q00_t050
-- name    : CK_CKLaneC_RSC2_BC_Top_q00_t050
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T11:19:54.915984+00:00
-- url     : https://prove2.me/theorems/e69d711b-044f-4466-8005-f3373c674fd4
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BC_Top (subtrees t_050)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BC_Top (subtrees t_050)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BC_Top (subtrees t_050)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BC_Top (subtrees t_050) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BC_Top (subtrees t_050).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_53.hex_4a.Def_CK_CKLaneC_RSC2_BC_0079
import Definitions.hex_7d.hex_0e.Def_CK_CKLaneC_RSC2_BC_0080
import Definitions.hex_77.hex_fa.Def_CK_CKLaneC_RSC2_BC_0081
import Definitions.hex_87.hex_0d.Def_CK_CKLaneC_RSC2_BC_0082

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BC_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BC_Top
open CKLaneC.RSCell

theorem t_050 : RegionPosI 6917529027641081856 8070450532247928832 9223372036854775808 13835058055282163712 16429131440647569408 17437937757178560512 :=
  (RegionPosI.split_t 11529215046068469760 (RegionPosI.split_b 7493989779944505344 CKLaneC.RSC2.BC_0079.region (RegionPosI.split_s 16933534598913064960 CKLaneC.RSC2.BC_0080.region CKLaneC.RSC2.BC_0081.region)) CKLaneC.RSC2.BC_0082.region)

end CKLaneC.RSC2.BC_Top



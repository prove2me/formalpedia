-- Prove2me | Definitions.hex_0f.hex_2c.Def_CK_CKLaneC_RSC2_BD_Top_q00_t080
-- name    : CK_CKLaneC_RSC2_BD_Top_q00_t080
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T08:59:23.796042+00:00
-- url     : https://prove2.me/theorems/0f2c54a8-8a65-4b1b-9e8c-3fd48db5ff4a
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BD_Top (subtrees t_080)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BD_Top (subtrees t_080)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BD_Top (subtrees t_080)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BD_Top (subtrees t_080) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BD_Top (subtrees t_080).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_49.hex_3b.Def_CK_CKLaneC_RSC2_BD_Top_q00_t078
import Definitions.hex_e0.hex_ec.Def_CK_CKLaneC_RSC2_BD_Top_q00_t079

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BD_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BD_Top
open CKLaneC.RSCell

theorem t_080 : RegionPosI 8070450532247928832 8646911284551352320 9223372036854775808 11529215046068469760 17437937757178560512 18446744073709551616 :=
  (RegionPosI.split_s 17942340915444056064 CKLaneC.RSC2.BD_Top.t_078 CKLaneC.RSC2.BD_Top.t_079)

end CKLaneC.RSC2.BD_Top



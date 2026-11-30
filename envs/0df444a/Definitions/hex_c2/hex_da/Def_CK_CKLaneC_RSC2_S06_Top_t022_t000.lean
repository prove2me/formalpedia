-- Prove2me | Definitions.hex_c2.hex_da.Def_CK_CKLaneC_RSC2_S06_Top_t022_t000
-- name    : CK_CKLaneC_RSC2_S06_Top_t022_t000
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T02:44:31.545627+00:00
-- url     : https://prove2.me/theorems/c2dac12f-9532-43f2-950c-a141c19e11b5
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S06_Top (subtrees t_022_000)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S06_Top (subtrees t_022_000)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S06_Top (subtrees t_022_000)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S06_Top (subtrees t_022_000) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S06_Top (subtrees t_022_000).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_b6.hex_9b.Def_CK_CKLaneC_RSC2_S06_0063
import Definitions.hex_9a.hex_06.Def_CK_CKLaneC_RSC2_S06_0064

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S06_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S06_Top
open CKLaneC.RSCell

theorem t_022_000 : RegionPosI 36028797018963968 54043195528445952 9223372036854775808 13835058055282163712 6917529027641081856 9223372036854775808 :=
  (RegionPosI.split_b 45035996273704960 CKLaneC.RSC2.S06_0063.region CKLaneC.RSC2.S06_0064.region)

end CKLaneC.RSC2.S06_Top



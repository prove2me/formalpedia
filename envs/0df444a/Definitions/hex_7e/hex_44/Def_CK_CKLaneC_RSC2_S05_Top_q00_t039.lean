-- Prove2me | Definitions.hex_7e.hex_44.Def_CK_CKLaneC_RSC2_S05_Top_q00_t039
-- name    : CK_CKLaneC_RSC2_S05_Top_q00_t039
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T23:12:21.035524+00:00
-- url     : https://prove2.me/theorems/7e444b8c-a49e-47f2-b40f-31092e7fd251
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S05_Top (subtrees t_039)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S05_Top (subtrees t_039)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S05_Top (subtrees t_039)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S05_Top (subtrees t_039) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S05_Top (subtrees t_039).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_3f.hex_fa.Def_CK_CKLaneC_RSC2_S05_Top_q00_t039_t001
import Definitions.hex_b1.hex_04.Def_CK_CKLaneC_RSC2_S05_Top_q00_t039_t002

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S05_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S05_Top
open CKLaneC.RSCell

theorem t_039 : RegionPosI 18014398509481984 36028797018963968 13835058055282163712 18446744073709551616 13835058055282163712 18446744073709551616 :=
  (RegionPosI.split_b 27021597764222976 CKLaneC.RSC2.S05_Top.t_039_001 CKLaneC.RSC2.S05_Top.t_039_002)

end CKLaneC.RSC2.S05_Top



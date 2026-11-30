-- Prove2me | Definitions.hex_05.hex_20.Def_CK_CKLaneC_RSC2_S02_Top_q00_t046_t003
-- name    : CK_CKLaneC_RSC2_S02_Top_q00_t046_t003
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T19:28:20.097746+00:00
-- url     : https://prove2.me/theorems/052065fb-e3c8-4129-928e-7e8b8986cdc6
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S02_Top (subtrees t_046_003)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S02_Top (subtrees t_046_003)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S02_Top (subtrees t_046_003)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S02_Top (subtrees t_046_003) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S02_Top (subtrees t_046_003).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_14.hex_3e.Def_CK_CKLaneC_RSC2_S02_Top_q00_t046_t001
import Definitions.hex_af.hex_fe.Def_CK_CKLaneC_RSC2_S02_Top_q00_t046_t002

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S02_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S02_Top
open CKLaneC.RSCell

theorem t_046_003 : RegionPosI 2251799813685248 3377699720527872 4611686018427387904 9223372036854775808 6917529027641081856 9223372036854775808 :=
  (RegionPosI.split_b 2814749767106560 CKLaneC.RSC2.S02_Top.t_046_001 CKLaneC.RSC2.S02_Top.t_046_002)

end CKLaneC.RSC2.S02_Top



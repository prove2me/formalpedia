-- Prove2me | Definitions.hex_76.hex_a2.Def_CK_CKLaneC_RSC2_S05_Top_q00_t012
-- name    : CK_CKLaneC_RSC2_S05_Top_q00_t012
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T20:52:41.511042+00:00
-- url     : https://prove2.me/theorems/76a289fb-3a21-4661-b287-82c642231ec4
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S05_Top (subtrees t_012)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S05_Top (subtrees t_012)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S05_Top (subtrees t_012)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S05_Top (subtrees t_012) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S05_Top (subtrees t_012).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_2e.hex_4a.Def_CK_CKLaneC_RSC2_S05_0043
import Definitions.hex_b3.hex_07.Def_CK_CKLaneC_RSC2_S05_0044
import Definitions.hex_2c.hex_52.Def_CK_CKLaneC_RSC2_S05_0045
import Definitions.hex_b8.hex_e5.Def_CK_CKLaneC_RSC2_S05_0046
import Definitions.hex_16.hex_a2.Def_CK_CKLaneC_RSC2_S05_0047

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S05_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S05_Top
open CKLaneC.RSCell

theorem t_012 : RegionPosI 18014398509481984 36028797018963968 0 4611686018427387904 4611686018427387904 6917529027641081856 :=
  (RegionPosI.split_b 27021597764222976 (RegionPosI.split_b 22517998136852480 (RegionPosI.split_s 5764607523034234880 CKLaneC.RSC2.S05_0043.region CKLaneC.RSC2.S05_0044.region) CKLaneC.RSC2.S05_0045.region) (RegionPosI.split_s 5764607523034234880 CKLaneC.RSC2.S05_0046.region CKLaneC.RSC2.S05_0047.region))

end CKLaneC.RSC2.S05_Top



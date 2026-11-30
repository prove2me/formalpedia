-- Prove2me | Definitions.hex_6e.hex_a9.Def_CK_CKLaneC_RSC2_S02_Top_q00_t039
-- name    : CK_CKLaneC_RSC2_S02_Top_q00_t039
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T16:21:54.633313+00:00
-- url     : https://prove2.me/theorems/6ea98d2e-de1d-4882-b576-a4148626adee
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S02_Top (subtrees t_039)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S02_Top (subtrees t_039)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S02_Top (subtrees t_039)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S02_Top (subtrees t_039) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S02_Top (subtrees t_039).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_f5.hex_f6.Def_CK_CKLaneC_RSC2_S02_0125
import Definitions.hex_4d.hex_9d.Def_CK_CKLaneC_RSC2_S02_0126
import Definitions.hex_ab.hex_83.Def_CK_CKLaneC_RSC2_S02_0127
import Definitions.hex_ff.hex_1f.Def_CK_CKLaneC_RSC2_S02_0128
import Definitions.hex_ed.hex_90.Def_CK_CKLaneC_RSC2_S02_0129
import Definitions.hex_19.hex_d3.Def_CK_CKLaneC_RSC2_S02_0130

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S02_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S02_Top
open CKLaneC.RSCell

theorem t_039 : RegionPosI 3377699720527872 4503599627370496 13835058055282163712 18446744073709551616 4611686018427387904 6917529027641081856 :=
  (RegionPosI.split_s 5764607523034234880 (RegionPosI.split_b 3940649673949184 (RegionPosI.split_s 5188146770730811392 CKLaneC.RSC2.S02_0125.region CKLaneC.RSC2.S02_0126.region) CKLaneC.RSC2.S02_0127.region) (RegionPosI.split_b 3940649673949184 (RegionPosI.split_s 6341068275337658368 CKLaneC.RSC2.S02_0128.region CKLaneC.RSC2.S02_0129.region) CKLaneC.RSC2.S02_0130.region))

end CKLaneC.RSC2.S02_Top



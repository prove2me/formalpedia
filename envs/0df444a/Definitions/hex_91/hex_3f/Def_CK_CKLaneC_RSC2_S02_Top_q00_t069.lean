-- Prove2me | Definitions.hex_91.hex_3f.Def_CK_CKLaneC_RSC2_S02_Top_q00_t069
-- name    : CK_CKLaneC_RSC2_S02_Top_q00_t069
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T15:57:29.896863+00:00
-- url     : https://prove2.me/theorems/913f3429-2627-4c09-a6bb-f371481fe9a6
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S02_Top (subtrees t_069)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S02_Top (subtrees t_069)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S02_Top (subtrees t_069)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S02_Top (subtrees t_069) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S02_Top (subtrees t_069).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_e9.hex_8d.Def_CK_CKLaneC_RSC2_S02_0212
import Definitions.hex_01.hex_fe.Def_CK_CKLaneC_RSC2_S02_0213
import Definitions.hex_5e.hex_93.Def_CK_CKLaneC_RSC2_S02_0214
import Definitions.hex_dc.hex_b4.Def_CK_CKLaneC_RSC2_S02_0215
import Definitions.hex_a1.hex_e4.Def_CK_CKLaneC_RSC2_S02_0216
import Definitions.hex_6e.hex_ef.Def_CK_CKLaneC_RSC2_S02_0217

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S02_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S02_Top
open CKLaneC.RSCell

theorem t_069 : RegionPosI 3377699720527872 4503599627370496 13835058055282163712 18446744073709551616 9223372036854775808 13835058055282163712 :=
  (RegionPosI.split_s 11529215046068469760 (RegionPosI.split_b 3940649673949184 (RegionPosI.split_s 10376293541461622784 CKLaneC.RSC2.S02_0212.region CKLaneC.RSC2.S02_0213.region) CKLaneC.RSC2.S02_0214.region) (RegionPosI.split_b 3940649673949184 (RegionPosI.split_s 12682136550675316736 CKLaneC.RSC2.S02_0215.region CKLaneC.RSC2.S02_0216.region) CKLaneC.RSC2.S02_0217.region))

end CKLaneC.RSC2.S02_Top



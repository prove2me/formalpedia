-- Prove2me | Definitions.hex_5e.hex_b6.Def_CK_CKLaneC_RSC2_S02_Top_q00_t016
-- name    : CK_CKLaneC_RSC2_S02_Top_q00_t016
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T22:01:48.042582+00:00
-- url     : https://prove2.me/theorems/5eb6e46f-86ca-4bdb-8079-90a3d9a190b3
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S02_Top (subtrees t_016)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S02_Top (subtrees t_016)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S02_Top (subtrees t_016)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S02_Top (subtrees t_016) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S02_Top (subtrees t_016).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_73.hex_0e.Def_CK_CKLaneC_RSC2_S02_0054
import Definitions.hex_74.hex_b0.Def_CK_CKLaneC_RSC2_S02_0055
import Definitions.hex_8d.hex_fa.Def_CK_CKLaneC_RSC2_S02_0056
import Definitions.hex_b9.hex_64.Def_CK_CKLaneC_RSC2_S02_0057
import Definitions.hex_7c.hex_c0.Def_CK_CKLaneC_RSC2_S02_0058
import Definitions.hex_92.hex_0b.Def_CK_CKLaneC_RSC2_S02_0059
import Definitions.hex_c1.hex_1f.Def_CK_CKLaneC_RSC2_S02_0060

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S02_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S02_Top
open CKLaneC.RSCell

theorem t_016 : RegionPosI 2251799813685248 4503599627370496 4611686018427387904 9223372036854775808 3458764513820540928 4611686018427387904 :=
  (RegionPosI.split_b 3377699720527872 (RegionPosI.split_b 2814749767106560 (RegionPosI.split_s 4035225266123964416 CKLaneC.RSC2.S02_0054.region CKLaneC.RSC2.S02_0055.region) (RegionPosI.split_s 4035225266123964416 CKLaneC.RSC2.S02_0056.region CKLaneC.RSC2.S02_0057.region)) (RegionPosI.split_b 3940649673949184 (RegionPosI.split_s 4035225266123964416 CKLaneC.RSC2.S02_0058.region CKLaneC.RSC2.S02_0059.region) CKLaneC.RSC2.S02_0060.region))

end CKLaneC.RSC2.S02_Top



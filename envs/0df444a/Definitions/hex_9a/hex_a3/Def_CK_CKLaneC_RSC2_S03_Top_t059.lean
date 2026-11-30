-- Prove2me | Definitions.hex_9a.hex_a3.Def_CK_CKLaneC_RSC2_S03_Top_t059
-- name    : CK_CKLaneC_RSC2_S03_Top_t059
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T12:16:46.833907+00:00
-- url     : https://prove2.me/theorems/9aa30cd7-7496-4cde-bc6e-ed9c589f23e9
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S03_Top (subtrees t_059)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S03_Top (subtrees t_059)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S03_Top (subtrees t_059)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S03_Top (subtrees t_059) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S03_Top (subtrees t_059).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_5a.hex_3a.Def_CK_CKLaneC_RSC2_S03_0175
import Definitions.hex_7c.hex_8a.Def_CK_CKLaneC_RSC2_S03_0176
import Definitions.hex_0d.hex_46.Def_CK_CKLaneC_RSC2_S03_0177
import Definitions.hex_29.hex_8a.Def_CK_CKLaneC_RSC2_S03_0178
import Definitions.hex_58.hex_9f.Def_CK_CKLaneC_RSC2_S03_0179
import Definitions.hex_61.hex_2e.Def_CK_CKLaneC_RSC2_S03_0180

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S03_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S03_Top
open CKLaneC.RSCell

theorem t_059 : RegionPosI 4503599627370496 9007199254740992 0 4611686018427387904 13835058055282163712 18446744073709551616 :=
  (RegionPosI.split_b 6755399441055744 (RegionPosI.split_b 5629499534213120 (RegionPosI.split_s 16140901064495857664 CKLaneC.RSC2.S03_0175.region CKLaneC.RSC2.S03_0176.region) (RegionPosI.split_s 16140901064495857664 CKLaneC.RSC2.S03_0177.region CKLaneC.RSC2.S03_0178.region)) (RegionPosI.split_b 7881299347898368 CKLaneC.RSC2.S03_0179.region CKLaneC.RSC2.S03_0180.region))

end CKLaneC.RSC2.S03_Top



-- Prove2me | Definitions.hex_2c.hex_f7.Def_CK_CKLaneC_RSC2_S10_Top_q00_t007
-- name    : CK_CKLaneC_RSC2_S10_Top_q00_t007
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T05:42:12.038332+00:00
-- url     : https://prove2.me/theorems/2cf7611b-966e-42b7-9cdf-875a676c0ce4
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S10_Top (subtrees t_007)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S10_Top (subtrees t_007)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S10_Top (subtrees t_007)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S10_Top (subtrees t_007) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S10_Top (subtrees t_007).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_77.hex_c2.Def_CK_CKLaneC_RSC2_S10_0012
import Definitions.hex_86.hex_05.Def_CK_CKLaneC_RSC2_S10_0013
import Definitions.hex_de.hex_6a.Def_CK_CKLaneC_RSC2_S10_0014
import Definitions.hex_b1.hex_0b.Def_CK_CKLaneC_RSC2_S10_0015

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S10_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S10_Top
open CKLaneC.RSCell

theorem t_007 : RegionPosI 576460752303423488 1152921504606846976 0 9223372036854775808 3458764513820540928 4611686018427387904 :=
  (RegionPosI.split_t 4611686018427387904 (RegionPosI.split_b 864691128455135232 CKLaneC.RSC2.S10_0012.region CKLaneC.RSC2.S10_0013.region) (RegionPosI.split_b 864691128455135232 CKLaneC.RSC2.S10_0014.region CKLaneC.RSC2.S10_0015.region))

end CKLaneC.RSC2.S10_Top



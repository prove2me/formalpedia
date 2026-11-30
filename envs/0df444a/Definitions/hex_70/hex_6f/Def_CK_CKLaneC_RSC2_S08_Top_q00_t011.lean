-- Prove2me | Definitions.hex_70.hex_6f.Def_CK_CKLaneC_RSC2_S08_Top_q00_t011
-- name    : CK_CKLaneC_RSC2_S08_Top_q00_t011
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T04:46:12.340733+00:00
-- url     : https://prove2.me/theorems/706faa68-86ab-4ed5-a87d-327262dfc631
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S08_Top (subtrees t_011)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S08_Top (subtrees t_011)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S08_Top (subtrees t_011)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S08_Top (subtrees t_011) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S08_Top (subtrees t_011).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_4f.hex_38.Def_CK_CKLaneC_RSC2_S08_0036
import Definitions.hex_39.hex_2e.Def_CK_CKLaneC_RSC2_S08_0037
import Definitions.hex_68.hex_6b.Def_CK_CKLaneC_RSC2_S08_0038
import Definitions.hex_6c.hex_6d.Def_CK_CKLaneC_RSC2_S08_0039
import Definitions.hex_94.hex_f9.Def_CK_CKLaneC_RSC2_S08_0040

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S08_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S08_Top
open CKLaneC.RSCell

theorem t_011 : RegionPosI 144115188075855872 288230376151711744 0 9223372036854775808 6917529027641081856 9223372036854775808 :=
  (RegionPosI.split_t 4611686018427387904 (RegionPosI.split_b 216172782113783808 CKLaneC.RSC2.S08_0036.region CKLaneC.RSC2.S08_0037.region) (RegionPosI.split_b 216172782113783808 (RegionPosI.split_b 180143985094819840 CKLaneC.RSC2.S08_0038.region CKLaneC.RSC2.S08_0039.region) CKLaneC.RSC2.S08_0040.region))

end CKLaneC.RSC2.S08_Top



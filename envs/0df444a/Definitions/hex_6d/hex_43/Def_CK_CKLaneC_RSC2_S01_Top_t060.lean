-- Prove2me | Definitions.hex_6d.hex_43.Def_CK_CKLaneC_RSC2_S01_Top_t060
-- name    : CK_CKLaneC_RSC2_S01_Top_t060
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T17:09:03.860141+00:00
-- url     : https://prove2.me/theorems/6d43376d-d919-498b-b3e0-d2f9e7192c8d
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_060)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_060)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_060)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_060) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_060).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_0d.hex_42.Def_CK_CKLaneC_RSC2_S01_Top_t060_t002
import Definitions.hex_b5.hex_7d.Def_CK_CKLaneC_RSC2_S01_Top_t060_t004

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_060 : RegionPosI 1125899906842624 1688849860263936 4611686018427387904 9223372036854775808 6917529027641081856 9223372036854775808 :=
  (RegionPosI.split_b 1407374883553280 CKLaneC.RSC2.S01_Top.t_060_002 CKLaneC.RSC2.S01_Top.t_060_004)

end CKLaneC.RSC2.S01_Top



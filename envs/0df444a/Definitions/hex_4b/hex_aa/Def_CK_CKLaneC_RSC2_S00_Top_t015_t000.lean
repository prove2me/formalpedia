-- Prove2me | Definitions.hex_4b.hex_aa.Def_CK_CKLaneC_RSC2_S00_Top_t015_t000
-- name    : CK_CKLaneC_RSC2_S00_Top_t015_t000
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T12:50:24.032987+00:00
-- url     : https://prove2.me/theorems/4baa7f69-80cf-4c9f-8f9f-1803b1d80764
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S00_Top (subtrees t_015_000)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S00_Top (subtrees t_015_000)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S00_Top (subtrees t_015_000)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S00_Top (subtrees t_015_000) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S00_Top (subtrees t_015_000).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_43.hex_43.Def_CK_CKLaneC_RSC2_S00_0059
import Definitions.hex_01.hex_1e.Def_CK_CKLaneC_RSC2_S00_0060

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S00_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S00_Top
open CKLaneC.RSCell

theorem t_015_000 : RegionPosI 844424930131968 985162418487296 4611686018427387904 9223372036854775808 4611686018427387904 5764607523034234880 :=
  (RegionPosI.split_s 5188146770730811392 CKLaneC.RSC2.S00_0059.region CKLaneC.RSC2.S00_0060.region)

end CKLaneC.RSC2.S00_Top



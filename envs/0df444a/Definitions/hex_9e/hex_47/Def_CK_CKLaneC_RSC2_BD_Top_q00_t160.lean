-- Prove2me | Definitions.hex_9e.hex_47.Def_CK_CKLaneC_RSC2_BD_Top_q00_t160
-- name    : CK_CKLaneC_RSC2_BD_Top_q00_t160
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T06:54:12.768233+00:00
-- url     : https://prove2.me/theorems/9e477ddd-2f01-4d5e-8cd1-7a6e12bf44d7
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BD_Top (subtrees t_160)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BD_Top (subtrees t_160)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BD_Top (subtrees t_160)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BD_Top (subtrees t_160) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BD_Top (subtrees t_160).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_b0.hex_ef.Def_CK_CKLaneC_RSC2_BD_0247
import Definitions.hex_28.hex_a1.Def_CK_CKLaneC_RSC2_BD_0248
import Definitions.hex_94.hex_10.Def_CK_CKLaneC_RSC2_BD_0249

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BD_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BD_Top
open CKLaneC.RSCell

theorem t_160 : RegionPosI 8935141660703064064 9223372036854775808 14987979559889010688 16140901064495857664 16429131440647569408 18446744073709551616 :=
  (RegionPosI.split_s 17437937757178560512 (RegionPosI.split_s 16933534598913064960 (RegionPosI.split_t 15564440312192434176 CKLaneC.RSC2.BD_0247.region CKLaneC.RSC2.BD_0248.region) CKLaneC.RSC2.BD_0249.region) (RegionPosI.excl 8935141660703064064 9223372036854775808 14987979559889010688 16140901064495857664 17437937757178560512 18446744073709551616 (by decide +kernel)))

end CKLaneC.RSC2.BD_Top



-- Prove2me | Definitions.hex_a1.hex_92.Def_CK_CKLaneC_RSC2_BC_Top_q00_t058
-- name    : CK_CKLaneC_RSC2_BC_Top_q00_t058
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T20:55:00.380858+00:00
-- url     : https://prove2.me/theorems/a192e51d-ac50-4f32-ac28-fa0531fa2a88
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BC_Top (subtrees t_058)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BC_Top (subtrees t_058)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BC_Top (subtrees t_058)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BC_Top (subtrees t_058) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BC_Top (subtrees t_058).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_ff.hex_98.Def_CK_CKLaneC_RSC2_BC_0092
import Definitions.hex_16.hex_bc.Def_CK_CKLaneC_RSC2_BC_0093
import Definitions.hex_4a.hex_41.Def_CK_CKLaneC_RSC2_BC_0094
import Definitions.hex_d7.hex_ab.Def_CK_CKLaneC_RSC2_BC_0095

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BC_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BC_Top
open CKLaneC.RSCell

theorem t_058 : RegionPosI 6917529027641081856 8070450532247928832 13835058055282163712 18446744073709551616 14411518807585587200 16429131440647569408 :=
  (RegionPosI.split_t 16140901064495857664 (RegionPosI.split_s 15420325124116578304 CKLaneC.RSC2.BC_0092.region CKLaneC.RSC2.BC_0093.region) (RegionPosI.split_s 15420325124116578304 CKLaneC.RSC2.BC_0094.region CKLaneC.RSC2.BC_0095.region))

end CKLaneC.RSC2.BC_Top



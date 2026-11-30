-- Prove2me | Definitions.hex_60.hex_e0.Def_CK_CKLaneC_RSC2_BD_Top_q00_t137
-- name    : CK_CKLaneC_RSC2_BD_Top_q00_t137
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T09:03:53.155779+00:00
-- url     : https://prove2.me/theorems/60e003c2-cc50-42eb-8613-46b4fac5edd8
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BD_Top (subtrees t_137)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BD_Top (subtrees t_137)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BD_Top (subtrees t_137)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BD_Top (subtrees t_137) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BD_Top (subtrees t_137).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_82.hex_2f.Def_CK_CKLaneC_RSC2_BD_Top_q00_t133
import Definitions.hex_38.hex_d6.Def_CK_CKLaneC_RSC2_BD_Top_q00_t136

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BD_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BD_Top
open CKLaneC.RSCell

theorem t_137 : RegionPosI 8070450532247928832 9223372036854775808 13835058055282163712 18446744073709551616 10376293541461622784 14411518807585587200 :=
  (RegionPosI.split_s 12393906174523604992 CKLaneC.RSC2.BD_Top.t_133 CKLaneC.RSC2.BD_Top.t_136)

end CKLaneC.RSC2.BD_Top



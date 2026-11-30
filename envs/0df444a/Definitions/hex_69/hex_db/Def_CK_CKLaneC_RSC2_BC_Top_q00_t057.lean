-- Prove2me | Definitions.hex_69.hex_db.Def_CK_CKLaneC_RSC2_BC_Top_q00_t057
-- name    : CK_CKLaneC_RSC2_BC_Top_q00_t057
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T20:22:17.843269+00:00
-- url     : https://prove2.me/theorems/69dba39f-871e-4ab9-8c3a-eb9c7a380f07
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BC_Top (subtrees t_057)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BC_Top (subtrees t_057)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BC_Top (subtrees t_057)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BC_Top (subtrees t_057) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BC_Top (subtrees t_057).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_93.hex_6d.Def_CK_CKLaneC_RSC2_BC_0089
import Definitions.hex_fa.hex_ee.Def_CK_CKLaneC_RSC2_BC_Top_q00_t057_t000

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BC_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BC_Top
open CKLaneC.RSCell

theorem t_057 : RegionPosI 6917529027641081856 8070450532247928832 13835058055282163712 18446744073709551616 10376293541461622784 14411518807585587200 :=
  (RegionPosI.split_s 12393906174523604992 CKLaneC.RSC2.BC_0089.region CKLaneC.RSC2.BC_Top.t_057_000)

end CKLaneC.RSC2.BC_Top



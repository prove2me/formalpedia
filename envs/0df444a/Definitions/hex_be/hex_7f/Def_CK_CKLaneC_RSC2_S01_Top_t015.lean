-- Prove2me | Definitions.hex_be.hex_7f.Def_CK_CKLaneC_RSC2_S01_Top_t015
-- name    : CK_CKLaneC_RSC2_S01_Top_t015
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T05:25:59.123988+00:00
-- url     : https://prove2.me/theorems/be7ff3fd-ce96-4534-9b66-d9bcb4edf8b9
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_015)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_015)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_015)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_015) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_015).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_55.hex_72.Def_CK_CKLaneC_RSC2_S01_0052
import Definitions.hex_ba.hex_75.Def_CK_CKLaneC_RSC2_S01_0053
import Definitions.hex_9b.hex_5e.Def_CK_CKLaneC_RSC2_S01_0054
import Definitions.hex_19.hex_ef.Def_CK_CKLaneC_RSC2_S01_0055
import Definitions.hex_7d.hex_9a.Def_CK_CKLaneC_RSC2_S01_0056
import Definitions.hex_27.hex_84.Def_CK_CKLaneC_RSC2_S01_0057
import Definitions.hex_aa.hex_35.Def_CK_CKLaneC_RSC2_S01_0058

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_015 : RegionPosI 1688849860263936 2251799813685248 13835058055282163712 18446744073709551616 2305843009213693952 3458764513820540928 :=
  (RegionPosI.split_s 2882303761517117440 (RegionPosI.split_b 1970324836974592 (RegionPosI.split_s 2594073385365405696 CKLaneC.RSC2.S01_0052.region CKLaneC.RSC2.S01_0053.region) (RegionPosI.split_s 2594073385365405696 CKLaneC.RSC2.S01_0054.region CKLaneC.RSC2.S01_0055.region)) (RegionPosI.split_b 1970324836974592 (RegionPosI.split_s 3170534137668829184 CKLaneC.RSC2.S01_0056.region CKLaneC.RSC2.S01_0057.region) CKLaneC.RSC2.S01_0058.region))

end CKLaneC.RSC2.S01_Top



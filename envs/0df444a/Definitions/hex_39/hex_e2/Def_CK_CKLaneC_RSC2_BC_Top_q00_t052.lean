-- Prove2me | Definitions.hex_39.hex_e2.Def_CK_CKLaneC_RSC2_BC_Top_q00_t052
-- name    : CK_CKLaneC_RSC2_BC_Top_q00_t052
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T07:50:38.22099+00:00
-- url     : https://prove2.me/theorems/39e2f163-1905-4841-b281-86df868c82a2
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BC_Top (subtrees t_052)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BC_Top (subtrees t_052)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BC_Top (subtrees t_052)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BC_Top (subtrees t_052) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BC_Top (subtrees t_052).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_63.hex_ec.Def_CK_CKLaneC_RSC2_BC_0086
import Definitions.hex_21.hex_51.Def_CK_CKLaneC_RSC2_BC_0087
import Definitions.hex_e4.hex_b1.Def_CK_CKLaneC_RSC2_BC_0088

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BC_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BC_Top
open CKLaneC.RSCell

theorem t_052 : RegionPosI 6917529027641081856 8070450532247928832 11529215046068469760 13835058055282163712 17437937757178560512 18446744073709551616 :=
  (RegionPosI.split_b 7493989779944505344 CKLaneC.RSC2.BC_0086.region (RegionPosI.split_b 7782220156096217088 CKLaneC.RSC2.BC_0087.region CKLaneC.RSC2.BC_0088.region))

end CKLaneC.RSC2.BC_Top



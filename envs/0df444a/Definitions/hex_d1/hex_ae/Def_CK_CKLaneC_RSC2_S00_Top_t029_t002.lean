-- Prove2me | Definitions.hex_d1.hex_ae.Def_CK_CKLaneC_RSC2_S00_Top_t029_t002
-- name    : CK_CKLaneC_RSC2_S00_Top_t029_t002
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T11:38:46.843059+00:00
-- url     : https://prove2.me/theorems/d1aeb698-d52c-422a-88ad-184e0808ffbe
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S00_Top (subtrees t_029_002)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S00_Top (subtrees t_029_002)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S00_Top (subtrees t_029_002)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S00_Top (subtrees t_029_002) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S00_Top (subtrees t_029_002).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_3b.hex_e1.Def_CK_CKLaneC_RSC2_S00_Top_t029_t000
import Definitions.hex_84.hex_37.Def_CK_CKLaneC_RSC2_S00_Top_t029_t001

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S00_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S00_Top
open CKLaneC.RSCell

theorem t_029_002 : RegionPosI 844424930131968 985162418487296 13835058055282163712 18446744073709551616 6917529027641081856 9223372036854775808 :=
  (RegionPosI.split_s 8070450532247928832 CKLaneC.RSC2.S00_Top.t_029_000 CKLaneC.RSC2.S00_Top.t_029_001)

end CKLaneC.RSC2.S00_Top



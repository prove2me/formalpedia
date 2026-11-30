-- Prove2me | Definitions.hex_86.hex_ac.Def_CK_CKLaneC_RSC2_S06_Top_t029
-- name    : CK_CKLaneC_RSC2_S06_Top_t029
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T21:25:06.227637+00:00
-- url     : https://prove2.me/theorems/86acdf3a-ed26-45e1-8e89-99cc3c1bb91d
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S06_Top (subtrees t_029)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S06_Top (subtrees t_029)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S06_Top (subtrees t_029)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S06_Top (subtrees t_029) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S06_Top (subtrees t_029).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_40.hex_58.Def_CK_CKLaneC_RSC2_S06_Top_t029_t002
import Definitions.hex_21.hex_f5.Def_CK_CKLaneC_RSC2_S06_Top_t029_t003

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S06_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S06_Top
open CKLaneC.RSCell

theorem t_029 : RegionPosI 36028797018963968 72057594037927936 9223372036854775808 13835058055282163712 9223372036854775808 13835058055282163712 :=
  (RegionPosI.split_b 54043195528445952 CKLaneC.RSC2.S06_Top.t_029_002 CKLaneC.RSC2.S06_Top.t_029_003)

end CKLaneC.RSC2.S06_Top



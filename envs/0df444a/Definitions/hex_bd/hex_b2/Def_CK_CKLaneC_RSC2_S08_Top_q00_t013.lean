-- Prove2me | Definitions.hex_bd.hex_b2.Def_CK_CKLaneC_RSC2_S08_Top_q00_t013
-- name    : CK_CKLaneC_RSC2_S08_Top_q00_t013
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T08:06:26.672802+00:00
-- url     : https://prove2.me/theorems/bdb244b2-0249-40a4-a19b-de23a5f4c5a9
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S08_Top (subtrees t_013)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S08_Top (subtrees t_013)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S08_Top (subtrees t_013)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S08_Top (subtrees t_013) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S08_Top (subtrees t_013).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_70.hex_6f.Def_CK_CKLaneC_RSC2_S08_Top_q00_t011
import Definitions.hex_c5.hex_81.Def_CK_CKLaneC_RSC2_S08_Top_q00_t012

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S08_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S08_Top
open CKLaneC.RSCell

theorem t_013 : RegionPosI 144115188075855872 288230376151711744 0 18446744073709551616 6917529027641081856 9223372036854775808 :=
  (RegionPosI.split_t 9223372036854775808 CKLaneC.RSC2.S08_Top.t_011 CKLaneC.RSC2.S08_Top.t_012)

end CKLaneC.RSC2.S08_Top



-- Prove2me | Definitions.hex_2a.hex_a3.Def_CK_CKLaneC_RSC2_S08_Top_q00_t018_t000
-- name    : CK_CKLaneC_RSC2_S08_Top_q00_t018_t000
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T20:57:58.976828+00:00
-- url     : https://prove2.me/theorems/2aa3c3a1-ee56-4aed-b49f-65a17ef9b9ce
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S08_Top (subtrees t_018_000)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S08_Top (subtrees t_018_000)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S08_Top (subtrees t_018_000)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S08_Top (subtrees t_018_000) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S08_Top (subtrees t_018_000).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_13.hex_01.Def_CK_CKLaneC_RSC2_S08_0067
import Definitions.hex_70.hex_a6.Def_CK_CKLaneC_RSC2_S08_0068

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S08_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S08_Top
open CKLaneC.RSCell

theorem t_018_000 : RegionPosI 144115188075855872 216172782113783808 9223372036854775808 13835058055282163712 13835058055282163712 18446744073709551616 :=
  (RegionPosI.split_b 180143985094819840 CKLaneC.RSC2.S08_0067.region CKLaneC.RSC2.S08_0068.region)

end CKLaneC.RSC2.S08_Top



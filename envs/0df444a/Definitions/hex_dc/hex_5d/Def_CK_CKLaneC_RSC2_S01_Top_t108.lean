-- Prove2me | Definitions.hex_dc.hex_5d.Def_CK_CKLaneC_RSC2_S01_Top_t108
-- name    : CK_CKLaneC_RSC2_S01_Top_t108
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T15:56:57.149782+00:00
-- url     : https://prove2.me/theorems/dc5d2721-56e7-4dc9-8f63-83dd2c889c8b
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_108)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_108)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_108)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_108) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_108).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_8f.hex_66.Def_CK_CKLaneC_RSC2_S01_Top_t104
import Definitions.hex_3a.hex_d0.Def_CK_CKLaneC_RSC2_S01_Top_t107

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_108 : RegionPosI 1125899906842624 2251799813685248 9223372036854775808 18446744073709551616 13835058055282163712 18446744073709551616 :=
  (RegionPosI.split_t 13835058055282163712 CKLaneC.RSC2.S01_Top.t_104 CKLaneC.RSC2.S01_Top.t_107)

end CKLaneC.RSC2.S01_Top



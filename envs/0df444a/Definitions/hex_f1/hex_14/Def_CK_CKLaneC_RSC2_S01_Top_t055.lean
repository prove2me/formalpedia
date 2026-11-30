-- Prove2me | Definitions.hex_f1.hex_14.Def_CK_CKLaneC_RSC2_S01_Top_t055
-- name    : CK_CKLaneC_RSC2_S01_Top_t055
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-11T06:25:11.119302+00:00
-- url     : https://prove2.me/theorems/f11421f7-956d-4646-ae6d-a00ec74b4fa5
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_055)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_055)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_055)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_055) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_055).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_da.hex_32.Def_CK_CKLaneC_RSC2_S01_Top_t033
import Definitions.hex_96.hex_a0.Def_CK_CKLaneC_RSC2_S01_Top_t054

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_055 : RegionPosI 1125899906842624 2251799813685248 0 18446744073709551616 3458764513820540928 6917529027641081856 :=
  (RegionPosI.split_s 4611686018427387904 CKLaneC.RSC2.S01_Top.t_033 CKLaneC.RSC2.S01_Top.t_054)

end CKLaneC.RSC2.S01_Top



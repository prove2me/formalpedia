-- Prove2me | Definitions.hex_c9.hex_d7.Def_CK_CKLaneC_RSC2_S10_Top_q00_t009
-- name    : CK_CKLaneC_RSC2_S10_Top_q00_t009
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T21:08:27.121206+00:00
-- url     : https://prove2.me/theorems/c9d720b6-ccff-429d-9e1c-4c509f0d4d76
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S10_Top (subtrees t_009)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S10_Top (subtrees t_009)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S10_Top (subtrees t_009)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S10_Top (subtrees t_009) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S10_Top (subtrees t_009).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_2c.hex_f7.Def_CK_CKLaneC_RSC2_S10_Top_q00_t007
import Definitions.hex_5c.hex_5b.Def_CK_CKLaneC_RSC2_S10_Top_q00_t008

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S10_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S10_Top
open CKLaneC.RSCell

theorem t_009 : RegionPosI 576460752303423488 1152921504606846976 0 18446744073709551616 3458764513820540928 4611686018427387904 :=
  (RegionPosI.split_t 9223372036854775808 CKLaneC.RSC2.S10_Top.t_007 CKLaneC.RSC2.S10_Top.t_008)

end CKLaneC.RSC2.S10_Top



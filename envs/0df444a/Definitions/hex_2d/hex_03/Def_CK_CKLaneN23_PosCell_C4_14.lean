-- Prove2me | Definitions.hex_2d.hex_03.Def_CK_CKLaneN23_PosCell_C4_14
-- name    : CK_CKLaneN23_PosCell_C4_14
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T05:48:22.196774+00:00
-- url     : https://prove2.me/theorems/2d03921a-3a3b-45c4-8fc6-2f46a9c4c2bb
-- title:
--   Courtade–Kumar proof module `CKLaneN23.PosCell.C4_14` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN23.PosCell.C4_14` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN23.PosCell.C4_14` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN23.PosCell.C4_14 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN23/PosCell/C4_14.lean)

import Definitions.hex_76.hex_b9.Def_CK_CKLaneN23_CPosSplit

-- ===== source module CKLaneN23.PosCell.C4_14 =====
section

/-! Corner positivity grid cell `(4, 14)`: kernel evaluation of `boxCell 4 14` (Lane N23b). -/

namespace CKLaneN23.CT

theorem cell_4_14 : boxCell 4 14 = true := by decide +kernel

end CKLaneN23.CT

end



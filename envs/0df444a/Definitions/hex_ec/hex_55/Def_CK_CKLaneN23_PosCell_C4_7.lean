-- Prove2me | Definitions.hex_ec.hex_55.Def_CK_CKLaneN23_PosCell_C4_7
-- name    : CK_CKLaneN23_PosCell_C4_7
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T06:39:46.799987+00:00
-- url     : https://prove2.me/theorems/ec558ded-639c-454a-a1da-9f4b0f9ad1e7
-- title:
--   Courtade–Kumar proof module `CKLaneN23.PosCell.C4_7` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN23.PosCell.C4_7` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN23.PosCell.C4_7` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN23.PosCell.C4_7 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN23/PosCell/C4_7.lean)

import Definitions.hex_76.hex_b9.Def_CK_CKLaneN23_CPosSplit

-- ===== source module CKLaneN23.PosCell.C4_7 =====
section

/-! Corner positivity grid cell `(4, 7)`: kernel evaluation of `boxCell 4 7` (Lane N23b). -/

namespace CKLaneN23.CT

theorem cell_4_7 : boxCell 4 7 = true := by decide +kernel

end CKLaneN23.CT

end



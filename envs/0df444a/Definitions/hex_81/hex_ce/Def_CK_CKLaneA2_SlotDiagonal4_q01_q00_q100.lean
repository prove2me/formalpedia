-- Prove2me | Definitions.hex_81.hex_ce.Def_CK_CKLaneA2_SlotDiagonal4_q01_q00_q100
-- name    : CK_CKLaneA2_SlotDiagonal4_q01_q00_q100
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T08:29:31.087973+00:00
-- url     : https://prove2.me/theorems/81cecc5c-1424-4873-93a5-5de7769688c4
-- title:
--   Courtade–Kumar proof module `CKLaneA2.SlotDiagonal4 (piece 2 of 4) (piece 1 of 3) (piece 1 of 3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneA2.SlotDiagonal4 (piece 2 of 4) (piece 1 of 3) (piece 1 of 3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneA2.SlotDiagonal4 (piece 2 of 4) (piece 1 of 3) (piece 1 of 3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneA2.SlotDiagonal4 (piece 2 of 4) (piece 1 of 3) (piece 1 of 3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA2/SlotDiagonal4 (piece 2 of 4) (piece 1 of 3) (piece 1 of 3).lean)

import Definitions.hex_f6.hex_e2.Def_CK_CKLaneA2_Diag4_M17
import Definitions.hex_61.hex_cf.Def_CK_CKLaneA2_Diag4_M18
import Definitions.hex_43.hex_29.Def_CK_CKLaneA2_Diag4_M20
import Definitions.hex_18.hex_4d.Def_CK_CKLaneA2_Diag4_M21
import Definitions.hex_5d.hex_c6.Def_CK_CKLaneA2_SlotDiagonal4_q01_q00_q01


namespace CKLaneA2.Diag4
open CKLaneA.Cell CKLaneA2
theorem n502_ok : treeOK (33 / 100 : ℚ) (333 / 1000 : ℚ) (0 : ℚ) (11 / 50 : ℚ) n502 = true :=
  treeOK_su (by decide +kernel) n503_ok n532_ok
end CKLaneA2.Diag4



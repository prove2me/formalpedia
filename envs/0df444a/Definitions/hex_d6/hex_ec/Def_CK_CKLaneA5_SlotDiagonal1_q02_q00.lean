-- Prove2me | Definitions.hex_d6.hex_ec.Def_CK_CKLaneA5_SlotDiagonal1_q02_q00
-- name    : CK_CKLaneA5_SlotDiagonal1_q02_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T07:07:08.225837+00:00
-- url     : https://prove2.me/theorems/d6eca736-20dc-4810-80b0-019e904a3609
-- title:
--   Courtade–Kumar proof module `CKLaneA5.SlotDiagonal1 (piece 3 of 4) (piece 1 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneA5.SlotDiagonal1 (piece 3 of 4) (piece 1 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneA5.SlotDiagonal1 (piece 3 of 4) (piece 1 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneA5.SlotDiagonal1 (piece 3 of 4) (piece 1 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA5/SlotDiagonal1 (piece 3 of 4) (piece 1 of 4).lean)

import Definitions.hex_74.hex_a6.Def_CK_CKLaneA5_SlotDiagonal1_q01


namespace CKLaneA5.Diag1
open CKLaneA.Cell CKLaneA5
def n408 : Tree := .sr (3 / 80 : ℚ) n409 n438
theorem n408_ok : treeOK (7 / 100 : ℚ) (2 / 25 : ℚ) (0 : ℚ) (3 / 40 : ℚ) n408 = true :=
  treeOK_sr (by decide +kernel) n409_ok n438_ok
def n348 : Tree := .su (7 / 100 : ℚ) n349 n408
theorem n348_ok : treeOK (3 / 50 : ℚ) (2 / 25 : ℚ) (0 : ℚ) (3 / 40 : ℚ) n348 = true :=
  treeOK_su (by decide +kernel) n349_ok n408_ok
end CKLaneA5.Diag1



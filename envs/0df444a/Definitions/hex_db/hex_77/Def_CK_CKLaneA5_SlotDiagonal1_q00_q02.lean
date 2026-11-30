-- Prove2me | Definitions.hex_db.hex_77.Def_CK_CKLaneA5_SlotDiagonal1_q00_q02
-- name    : CK_CKLaneA5_SlotDiagonal1_q00_q02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T02:17:10.090711+00:00
-- url     : https://prove2.me/theorems/db7743f4-dd31-43a3-a382-abf3862ac274
-- title:
--   Courtade–Kumar proof module `CKLaneA5.SlotDiagonal1 (piece 1 of 4) (piece 3 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneA5.SlotDiagonal1 (piece 1 of 4) (piece 3 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneA5.SlotDiagonal1 (piece 1 of 4) (piece 3 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneA5.SlotDiagonal1 (piece 1 of 4) (piece 3 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA5/SlotDiagonal1 (piece 1 of 4) (piece 3 of 4).lean)

import Definitions.hex_65.hex_ff.Def_CK_CKLaneA5_SlotDiagonal1_q00_q01

namespace CKLaneA5.Diag1
open CKLaneA.Cell CKLaneA5
def n4 : Tree := .sr (3 / 80 : ℚ) n5 n86
theorem n4_ok : treeOK (1 / 50 : ℚ) (3 / 100 : ℚ) (0 : ℚ) (3 / 40 : ℚ) n4 = true :=
  treeOK_sr (by decide +kernel) n5_ok n86_ok
def n138 : Tree := .su (7 / 200 : ℚ) n139 n168
theorem n138_ok : treeOK (3 / 100 : ℚ) (1 / 25 : ℚ) (0 : ℚ) (3 / 80 : ℚ) n138 = true :=
  treeOK_su (by decide +kernel) n139_ok n168_ok
end CKLaneA5.Diag1



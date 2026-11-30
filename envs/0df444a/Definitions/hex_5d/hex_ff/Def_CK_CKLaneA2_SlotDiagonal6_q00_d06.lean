-- Prove2me | Definitions.hex_5d.hex_ff.Def_CK_CKLaneA2_SlotDiagonal6_q00_d06
-- name    : CK_CKLaneA2_SlotDiagonal6_q00_d06
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-03T04:56:41.348916+00:00
-- url     : https://prove2.me/theorems/5dff8f64-9feb-4a73-bd51-a10bc688a7ab
-- title:
--   Courtade–Kumar proof module `CKLaneA2.SlotDiagonal6 (piece)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneA2.SlotDiagonal6 (piece)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneA2.SlotDiagonal6 (piece)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneA2.SlotDiagonal6 (piece) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA2/SlotDiagonal6 (piece).lean)

import Definitions.hex_e5.hex_5d.Def_CK_CKLaneA2_SlotDiagonal6_q00_d02
import Definitions.hex_39.hex_90.Def_CK_CKLaneA2_SlotDiagonal6_q00_d05
namespace CKLaneA2.Diag6
open CKLaneA.Cell CKLaneA2

def n3 : Tree := .su (297 / 800 : ℚ) n4 n105

theorem n3_ok : treeOK (37 / 100 : ℚ) (149 / 400 : ℚ) (0 : ℚ) (3 / 10 : ℚ) n3 = true :=
  treeOK_su (by decide +kernel) n4_ok n105_ok

end CKLaneA2.Diag6



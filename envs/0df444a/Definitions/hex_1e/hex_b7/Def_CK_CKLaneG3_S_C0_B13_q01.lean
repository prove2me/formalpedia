-- Prove2me | Definitions.hex_1e.hex_b7.Def_CK_CKLaneG3_S_C0_B13_q01
-- name    : CK_CKLaneG3_S_C0_B13_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-11T02:31:12.890979+00:00
-- url     : https://prove2.me/theorems/1eb78714-1a1b-41c9-8e65-b8eb70e535a2
-- title:
--   Courtade–Kumar proof module `CKLaneG3.S.C0.B13 (piece 2 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneG3.S.C0.B13 (piece 2 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneG3.S.C0.B13 (piece 2 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneG3.S.C0.B13 (piece 2 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneG3/S/C0/B13 (piece 2 of 4).lean)

import Definitions.hex_4b.hex_e0.Def_CK_CKLaneG3_S_C0_B13_q01_q02

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneG3.S.C0.B13
open CKLaneD CKLaneG3
def r_50300015212402_5 : List (ℕ × ℕ × ℕ) := [(18, 6, 15), (18, 24, 5), (18, 32, 3), (18, 36, 1), (18, 35, 1), (18, 37, 11), (18, 49, 2), (18, 52, 1), (18, 5, 1), (18, 53, 1), (18, 55, 2), (19, 0, 2), (18, 51, 1), (18, 54, 1), (18, 57, 1), (19, 2, 4), (19, 9, 9), (19, 20, 3), (19, 6, 2), (19, 26, 2), (19, 18, 1), (19, 23, 2), (18, 21, 2), (19, 29, 2), (18, 29, 2), (19, 32, 2), (18, 23, 1), (19, 31, 1), (18, 31, 1), (19, 34, 3), (19, 38, 3), (19, 42, 2), (19, 45, 1), (18, 48, 1), (19, 46, 1), (19, 37, 1), (19, 41, 1), (19, 44, 1), (19, 47, 12), (19, 60, 2), (19, 59, 1), (19, 62, 7), (20, 0, 8), (20, 9, 3), (20, 13, 2), (20, 16, 2), (20, 19, 5), (20, 25, 4), (21, 5, 7), (21, 15, 2), (20, 24, 1), (21, 17, 6), (21, 25, 3), (22, 73, 4), (22, 80, 9), (22, 92, 3), (22, 96, 1), (22, 95, 1), (22, 77, 2), (22, 97, 2), (22, 89, 2), (22, 100, 2), (22, 103, 1), (22, 105, 2), (22, 104, 1), (22, 107, 9), (23, 0, 7), (23, 8, 2), (23, 11, 3), (23, 15, 2), (23, 18, 1), (23, 7, 1), (23, 19, 1), (25, 85, 5), (26, 0, 3), (26, 5, 2), (26, 8, 3), (26, 12, 11), (26, 26, 9), (26, 36, 1), (26, 35, 1), (26, 37, 4), (26, 42, 2), (26, 45, 2), (26, 48, 2), (26, 51, 1), (26, 53, 3), (26, 58, 3), (27, 0, 1), (27, 4, 1), (26, 52, 1), (27, 5, 1), (27, 7, 3), (25, 90, 1), (26, 3, 2), (26, 7, 1), (26, 11, 1), (27, 12, 4), (27, 17, 2), (26, 23, 2)]
end CKLaneG3.S.C0.B13



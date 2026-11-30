-- Prove2me | Definitions.hex_4b.hex_e0.Def_CK_CKLaneG3_S_C0_B13_q01_q02
-- name    : CK_CKLaneG3_S_C0_B13_q01_q02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-11T00:07:44.938821+00:00
-- url     : https://prove2.me/theorems/4be08323-189a-4904-a247-7b9ca2d621d1
-- title:
--   Courtade–Kumar proof module `CKLaneG3.S.C0.B13 (piece 2 of 4) (piece 3 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneG3.S.C0.B13 (piece 2 of 4) (piece 3 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneG3.S.C0.B13 (piece 2 of 4) (piece 3 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneG3.S.C0.B13 (piece 2 of 4) (piece 3 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneG3/S/C0/B13 (piece 2 of 4) (piece 3 of 4).lean)

import Definitions.hex_26.hex_f2.Def_CK_CKLaneG3_S_C0_B13_q01_q02_q01

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneG3.S.C0.B13
open CKLaneD CKLaneG3
def r_50300015212402_4 : List (ℕ × ℕ × ℕ) := [(39, 75, 2), (39, 78, 1), (40, 0, 15), (40, 16, 1), (40, 15, 1), (40, 17, 2), (40, 20, 2), (40, 23, 3), (40, 28, 2), (40, 31, 1), (40, 19, 1), (40, 32, 1), (40, 34, 3), (40, 39, 3), (40, 45, 1), (20, 55, 1), (40, 46, 1), (40, 48, 3), (40, 37, 1), (40, 42, 2), (40, 47, 1), (40, 51, 4), (21, 1, 1), (40, 55, 12), (40, 70, 1), (41, 0, 7), (41, 8, 2), (40, 67, 2), (41, 11, 2), (39, 71, 1), (39, 74, 1), (39, 64, 1), (39, 77, 1), (41, 14, 1), (41, 16, 1), (40, 22, 1), (40, 26, 2), (40, 30, 1), (40, 33, 1), (41, 15, 1), (41, 17, 1), (40, 38, 1), (40, 44, 1), (41, 18, 1), (21, 98, 1), (41, 7, 1), (41, 10, 1), (40, 69, 1), (41, 13, 1), (41, 19, 11), (41, 31, 5), (41, 39, 9), (41, 30, 1), (41, 51, 2), (41, 54, 1), (41, 53, 1), (41, 55, 7), (41, 63, 2), (41, 62, 1), (41, 65, 8), (42, 0, 5), (42, 6, 2), (42, 5, 1), (42, 8, 17), (42, 26, 3), (42, 31, 2), (42, 34, 3), (43, 7, 1), (43, 9, 5), (43, 8, 1), (43, 14, 12), (43, 29, 6), (41, 36, 2), (44, 62, 2), (41, 48, 2), (44, 65, 2), (41, 38, 1), (44, 64, 1), (41, 50, 1), (44, 67, 3), (44, 71, 3), (44, 75, 2), (44, 78, 2), (44, 70, 1), (44, 74, 1), (44, 77, 1), (44, 80, 1), (42, 25, 1), (42, 29, 2), (42, 33, 1), (42, 37, 1), (44, 81, 4), (45, 0, 2), (43, 26, 2), (45, 3, 2), (44, 85, 1), (45, 2, 1), (43, 28, 1), (45, 5, 1), (18, 0, 5)]
end CKLaneG3.S.C0.B13



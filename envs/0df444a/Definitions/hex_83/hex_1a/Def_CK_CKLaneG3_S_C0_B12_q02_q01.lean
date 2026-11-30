-- Prove2me | Definitions.hex_83.hex_1a.Def_CK_CKLaneG3_S_C0_B12_q02_q01
-- name    : CK_CKLaneG3_S_C0_B12_q02_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T08:45:14.563661+00:00
-- url     : https://prove2.me/theorems/831a68ce-62b1-4ac6-91a6-960210292354
-- title:
--   Courtade–Kumar proof module `CKLaneG3.S.C0.B12 (piece 3 of 4) (piece 2 of 3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneG3.S.C0.B12 (piece 3 of 4) (piece 2 of 3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneG3.S.C0.B12 (piece 3 of 4) (piece 2 of 3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneG3.S.C0.B12 (piece 3 of 4) (piece 2 of 3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneG3/S/C0/B12 (piece 3 of 4) (piece 2 of 3).lean)

import Definitions.hex_73.hex_f3.Def_CK_CKLaneG3_S_C0_B12_q02_q00

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneG3.S.C0.B12
open CKLaneD CKLaneG3
def r_50203001531_9 : List (ℕ × ℕ × ℕ) := [(14, 104, 1), (38, 6, 5), (14, 119, 1), (14, 126, 1), (38, 12, 2), (38, 3, 2), (38, 16, 2), (38, 11, 1), (38, 14, 2), (14, 128, 1), (38, 19, 2), (14, 133, 1), (14, 135, 1), (14, 129, 1), (38, 21, 4), (38, 26, 3), (38, 30, 2), (38, 33, 2), (38, 25, 1), (38, 29, 1), (38, 32, 1), (38, 35, 1), (15, 5, 1), (15, 7, 1), (15, 10, 1), (15, 13, 1), (38, 36, 2), (15, 15, 2), (38, 38, 2), (15, 21, 1), (15, 23, 2), (15, 17, 1), (38, 40, 2), (38, 43, 2), (38, 46, 3), (38, 50, 2), (38, 53, 1), (38, 42, 1), (38, 54, 1), (38, 56, 2), (38, 59, 3), (38, 63, 2), (38, 66, 1), (15, 62, 1), (38, 67, 1), (38, 58, 1), (38, 62, 1), (38, 65, 1), (38, 68, 1), (16, 3, 1), (16, 11, 1), (38, 69, 1), (38, 71, 1), (38, 70, 1), (16, 14, 1), (16, 16, 1), (16, 19, 1), (16, 23, 1), (38, 72, 5), (17, 43, 1), (17, 46, 1), (17, 40, 1), (17, 49, 1), (38, 78, 4), (38, 83, 2), (38, 77, 1), (38, 86, 2), (38, 5, 1), (38, 18, 1), (38, 88, 2), (38, 45, 1), (38, 49, 1), (38, 52, 1), (38, 55, 1), (38, 94, 4), (38, 90, 1), (38, 82, 1), (38, 85, 1), (38, 98, 2), (18, 32, 1), (18, 48, 1), (38, 104, 2), (19, 14, 1), (19, 18, 1), (19, 21, 1), (19, 24, 1), (39, 0, 4), (38, 106, 1), (19, 42, 1), (19, 60, 1), (39, 4, 2), (38, 107, 1), (39, 7, 2), (38, 108, 1), (39, 6, 1), (39, 9, 2), (39, 12, 2), (20, 113, 1), (39, 15, 2), (39, 11, 1)]
end CKLaneG3.S.C0.B12



-- Prove2me | Definitions.hex_45.hex_a7.Def_CK_CKLaneG3_S_C0_B12_q00_q00
-- name    : CK_CKLaneG3_S_C0_B12_q00_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T22:44:29.861704+00:00
-- url     : https://prove2.me/theorems/45a72b59-3a68-4f2a-a9e7-3d292f0ce73a
-- title:
--   Courtade–Kumar proof module `CKLaneG3.S.C0.B12 (piece 1 of 3) (piece 1 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneG3.S.C0.B12 (piece 1 of 3) (piece 1 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneG3.S.C0.B12 (piece 1 of 3) (piece 1 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneG3.S.C0.B12 (piece 1 of 3) (piece 1 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneG3/S/C0/B12 (piece 1 of 3) (piece 1 of 4).lean)

import Definitions.hex_07.hex_59.Def_CK_CKLaneG3_S_C0_B12_q00_q00_q01

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneG3.S.C0.B12
open CKLaneD CKLaneG3
def r_50203001530_0 : List (ℕ × ℕ × ℕ) := [(21, 16, 5), (21, 22, 11), (0, 62, 10), (21, 35, 4), (21, 51, 2), (21, 39, 2), (21, 53, 1), (21, 41, 4), (21, 55, 4), (21, 45, 2), (21, 59, 2), (21, 63, 1), (21, 33, 2), (21, 64, 6), (21, 47, 2), (21, 54, 1), (21, 72, 2), (21, 49, 2), (21, 61, 2), (21, 74, 2), (21, 80, 4), (21, 88, 2), (21, 84, 2), (21, 90, 2), (21, 93, 2), (21, 86, 2), (21, 92, 1), (21, 97, 2), (21, 95, 2), (21, 21, 1), (21, 101, 3), (21, 70, 2), (21, 106, 3), (21, 76, 2), (21, 118, 1), (21, 78, 2), (21, 123, 1), (21, 109, 4), (21, 119, 2), (21, 124, 2), (21, 99, 2), (21, 128, 1), (21, 138, 2), (21, 129, 4), (0, 78, 8), (0, 94, 4), (21, 140, 1), (0, 98, 2), (21, 149, 12), (0, 104, 10), (21, 141, 1), (21, 163, 1), (21, 142, 1), (21, 164, 1), (21, 143, 1), (21, 165, 1), (21, 144, 1), (21, 166, 1), (21, 171, 1), (21, 161, 2), (21, 172, 6), (0, 121, 4), (21, 145, 1), (21, 167, 1), (0, 131, 4), (21, 146, 1), (21, 168, 1), (0, 143, 8), (0, 159, 4), (21, 178, 1), (0, 163, 2), (21, 147, 1), (21, 169, 1), (21, 185, 1), (21, 148, 1), (21, 170, 1), (21, 186, 1), (21, 179, 6), (21, 187, 1), (23, 138, 13), (23, 155, 12), (23, 171, 12), (23, 189, 14), (23, 151, 4), (22, 65, 1), (22, 73, 1), (23, 167, 4), (22, 66, 1), (22, 74, 1), (23, 183, 4), (22, 100, 1), (23, 187, 2), (23, 203, 4), (22, 101, 2), (0, 167, 12), (0, 187, 9), (23, 207, 13), (23, 224, 12), (22, 67, 1), (0, 179, 2)]
end CKLaneG3.S.C0.B12



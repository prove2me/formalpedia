-- Prove2me | Definitions.hex_81.hex_5b.Def_CK_CKLaneG3_S_C0_B12_q00_q02
-- name    : CK_CKLaneG3_S_C0_B12_q00_q02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T03:13:17.134802+00:00
-- url     : https://prove2.me/theorems/815bfb89-5ea2-4c4c-852e-e9266eeab5a1
-- title:
--   Courtade–Kumar proof module `CKLaneG3.S.C0.B12 (piece 1 of 3) (piece 3 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneG3.S.C0.B12 (piece 1 of 3) (piece 3 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneG3.S.C0.B12 (piece 1 of 3) (piece 3 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneG3.S.C0.B12 (piece 1 of 3) (piece 3 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneG3/S/C0/B12 (piece 1 of 3) (piece 3 of 4).lean)

import Definitions.hex_26.hex_c6.Def_CK_CKLaneG3_S_C0_B12_q00_q02_q01

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneG3.S.C0.B12
open CKLaneD CKLaneG3
def r_50203001530_6 : List (ℕ × ℕ × ℕ) := [(26, 169, 1), (26, 161, 4), (26, 170, 2), (26, 126, 2), (26, 174, 2), (26, 128, 2), (26, 176, 2), (26, 130, 1), (26, 178, 1), (26, 131, 1), (26, 179, 1), (26, 181, 2), (26, 190, 3), (26, 183, 2), (26, 139, 2), (26, 193, 1), (26, 185, 2), (26, 194, 2), (26, 187, 1), (26, 196, 2), (26, 200, 3), (26, 211, 3), (26, 203, 1), (26, 214, 4), (26, 204, 2), (26, 218, 2), (26, 206, 2), (26, 220, 2), (26, 225, 3), (26, 230, 3), (26, 240, 1), (26, 233, 2), (26, 248, 2), (26, 241, 1), (26, 250, 5), (26, 263, 4), (26, 273, 3), (26, 267, 2), (26, 276, 2), (26, 283, 1), (26, 291, 4), (26, 284, 1), (26, 295, 1), (26, 235, 2), (26, 242, 2), (26, 237, 1), (26, 244, 2), (26, 238, 1), (26, 246, 1), (26, 239, 1), (26, 247, 1), (26, 255, 2), (27, 35, 2), (26, 257, 2), (27, 37, 2), (26, 259, 1), (27, 39, 1), (26, 260, 1), (27, 40, 1), (26, 269, 1), (26, 278, 2), (26, 270, 1), (26, 280, 1), (26, 271, 1), (26, 281, 1), (26, 272, 1), (26, 282, 1), (26, 285, 2), (26, 296, 2), (26, 287, 2), (26, 298, 2), (26, 289, 1), (26, 300, 1), (26, 290, 1), (26, 301, 1), (28, 204, 3), (28, 208, 1), (28, 210, 6), (28, 218, 1), (28, 216, 2), (28, 227, 1), (28, 219, 2), (28, 235, 2), (28, 228, 1), (28, 221, 2), (28, 229, 2), (28, 223, 2), (28, 231, 2), (28, 237, 9), (28, 254, 2), (28, 246, 2), (28, 256, 2), (28, 248, 2), (28, 258, 2), (28, 264, 2), (28, 207, 1), (28, 209, 1), (28, 272, 1), (28, 266, 2), (28, 273, 2)]
end CKLaneG3.S.C0.B12



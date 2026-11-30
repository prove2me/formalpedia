-- Prove2me | Definitions.hex_b7.hex_31.Def_CK_CKLaneG3_S_C2_B4_q01_q00
-- name    : CK_CKLaneG3_S_C2_B4_q01_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T16:30:21.317542+00:00
-- url     : https://prove2.me/theorems/b731d75b-af03-4afb-935f-0624510f7384
-- title:
--   Courtade–Kumar proof module `CKLaneG3.S.C2.B4 (piece 2 of 3) (piece 1 of 3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneG3.S.C2.B4 (piece 2 of 3) (piece 1 of 3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneG3.S.C2.B4 (piece 2 of 3) (piece 1 of 3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneG3.S.C2.B4 (piece 2 of 3) (piece 1 of 3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneG3/S/C2/B4 (piece 2 of 3) (piece 1 of 3).lean)

import Definitions.hex_5b.hex_2a.Def_CK_CKLaneG3_S_C2_B4_q00


set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneG3.S.C2.B4
open CKLaneD CKLaneG3
/-- chunk `50203001530`: 512 label-2 leaves. -/
theorem c_50203001530 : ∀ q ∈ CKLaneG3.S.Chunk.C_50203001530.t.leavesR [0, 3, 5, 1, 0, 0, 3, 0, 2, 0, 5], q.2 = 2 → SLeafOK (sBox q.1) :=
  sub_family_of_slices (Q := fun p => SLeafOK (sBox p)) CKLaneG3.S.Chunk.C_50203001530.t 2 [0, 3, 5, 1, 0, 0, 3, 0, 2, 0, 5] SH id SH_ok
    (r_50203001530_0) (by decide +kernel)

def r_50203001531_0 : List (ℕ × ℕ × ℕ) := [(18, 86, 30), (19, 0, 117), (20, 0, 21)]
end CKLaneG3.S.C2.B4



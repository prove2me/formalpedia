-- Prove2me | Definitions.hex_5a.hex_3f.Def_CK_CKLaneM03_Family_F08_q00_q01_q03
-- name    : CK_CKLaneM03_Family_F08_q00_q01_q03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T06:02:28.505178+00:00
-- url     : https://prove2.me/theorems/5a3fe64a-fd5b-4d9a-b445-763f9a13ffc4
-- title:
--   Courtade–Kumar proof module `CKLaneM03.Family.F08 (piece 1 of 4) (piece 2 of 4) (piece 4 of 5)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM03.Family.F08 (piece 1 of 4) (piece 2 of 4) (piece 4 of 5)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM03.Family.F08 (piece 1 of 4) (piece 2 of 4) (piece 4 of 5)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM03.Family.F08 (piece 1 of 4) (piece 2 of 4) (piece 4 of 5) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM03/Family/F08 (piece 1 of 4) (piece 2 of 4) (piece 4 of 5).lean)

import Definitions.hex_27.hex_cf.Def_CK_CKLaneM03_Family_F08_q00_q01_q02

namespace CKLaneM03.EP
open CKLaneM03
namespace P0204
/-- Archived `endpoint` leaves of shard P0204 (path order). -/
def leaves : List (List ℕ) := [[5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,4,2,0,4], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,4,2,0,5,2], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,4,2,0,5,3], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,4,2,1,4], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,4,2,1,5,2], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,4,2,1,5,3], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,4,3,0,4], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,4,3,0,5], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,4,3,1,4], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,4,3,1,5], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,2,0,4,2], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,2,0,4,3], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,2,1,4,2], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,2,1,4,3], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,3,0,4,2], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,3,0,4,3], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,3,0,5,2], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,3,0,5,3], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,3,1,4,2], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,3,1,4,3], [5,0,3,0,0,1,0,4,3,1,5,2,0,5,2,1,5,3,1,5,3,1,5,3]]

end P0204
end CKLaneM03.EP



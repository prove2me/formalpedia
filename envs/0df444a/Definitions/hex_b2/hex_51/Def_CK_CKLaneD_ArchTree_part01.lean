-- Prove2me | Definitions.hex_b2.hex_51.Def_CK_CKLaneD_ArchTree_part01
-- name    : CK_CKLaneD_ArchTree_part01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T06:09:01.551294+00:00
-- url     : https://prove2.me/theorems/b2512803-38f6-483f-a541-3a55f82927b5
-- title:
--   Courtade–Kumar proof module `CKLaneD.ArchTree (part 2 of 3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneD.ArchTree (part 2 of 3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneD.ArchTree (part 2 of 3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneD.ArchTree (part 2 of 3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneD/ArchTree (part 2 of 3).lean)

import Definitions.hex_91.hex_b1.Def_CK_CKLaneD_ArchTree_part01_q00

namespace CKLaneD
namespace ArchTree
local notation "L" => PTree.leaf
local notation "N" => PTree.node
/-- Archived `endpoint_plane_taylor` leaf paths, in archive order. -/
def endpointPaths : List (List ℕ) :=
  (archTree.leaves.filter (fun x => x.2 = 0)).map Prod.fst
end ArchTree
end CKLaneD



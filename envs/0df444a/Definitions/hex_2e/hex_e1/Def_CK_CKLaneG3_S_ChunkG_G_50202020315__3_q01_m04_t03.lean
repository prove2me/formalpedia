-- Prove2me | Definitions.hex_2e.hex_e1.Def_CK_CKLaneG3_S_ChunkG_G_50202020315__3_q01_m04_t03
-- name    : CK_CKLaneG3_S_ChunkG_G_50202020315__3_q01_m04_t03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T21:17:17.280423+00:00
-- url     : https://prove2.me/theorems/2ee12325-5e1c-44d4-8fb4-9c8f741ce6f7
-- title:
--   Courtade–Kumar proof module `CKLaneG3.S.ChunkG.G_50202020315 (module block 5 of 6) (subtrees 4 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneG3.S.ChunkG.G_50202020315 (module block 5 of 6) (subtrees 4 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneG3.S.ChunkG.G_50202020315 (module block 5 of 6) (subtrees 4 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneG3.S.ChunkG.G_50202020315 (module block 5 of 6) (subtrees 4 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneG3/S/ChunkG/G_50202020315 (module block 5 of 6) (subtrees 4 of 4).lean)

import Definitions.hex_8c.hex_cb.Def_CK_CKLaneG3_S_ChunkG_G_50202020315__3_q01_m04_t02

namespace CKLaneG3.S.Chunk.C_503001053043152
open CKLaneD
local notation "L" => PTree.leaf
local notation "N" => PTree.node

set_option maxRecDepth 100000 in
def t_sub_017 : PTree :=
  (N 1 (N 0 (N 2 (N 1 (N 0 (N 2 (N 1 (N 0 (L 1) (L 1)) (N 0 (L 1) (L 1))) (N 1 (L 3) (L 3))) (N 2 (N 1 (L 3) (L 3)) (N 1 (L 1) (L 1)))) (N 0 (N 2 (N 1 (N 0 (L 1) (L 1)) (N 0 (L 3) (L 1))) (N 1 (N 0 (L 1) (L 1)) (N 0 (L 1) (L 1)))) (N 2 (N 1 (N 0 (L 1) (L 1)) (N 0 (L 1) (L 1))) (N 1 (L 3) (L 3))))) (N 1 (N 0 (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))) (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1)))) (N 0 (N 2 (N 1 (L 1) (L 3)) (N 1 (L 1) (L 1))) (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1)))))) (N 2 (N 1 (N 0 (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))) (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1)))) (N 0 (N 2 (N 1 (L 3) (L 3)) (N 1 (L 1) (L 1))) (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))))) (N 1 (N 0 (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))) (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1)))) (N 0 (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))) (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))))))) (N 0 (N 2 (N 1 (N 0 (N 2 (N 1 (N 0 (L 3) (L 3)) (N 0 (N 2 (N 1 (L 1) (L 1)) (L 3)) (L 3))) (N 1 (N 0 (L 1) (L 1)) (N 0 (L 3) (L 1)))) (N 2 (N 1 (N 0 (L 1) (L 1)) (N 0 (L 3) (L 1))) (N 1 (N 0 (L 1) (L 1)) (N 0 (L 1) (L 1))))) (N 0 (N 2 (N 1 (N 0 (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))) (N 2 (N 1 (L 1) (L 1)) (L 3))) (N 0 (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))) (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))))) (N 1 (N 0 (L 3) (L 3)) (N 0 (N 2 (N 1 (L 1) (L 1)) (L 1)) (L 3)))) (N 2 (N 1 (N 0 (L 3) (L 3)) (N 0 (N 2 (N 1 (L 1) (L 1)) (L 3)) (L 3))) (N 1 (N 0 (L 1) (L 1)) (N 0 (L 3) (L 1)))))) (N 1 (N 0 (N 2 (N 1 (L 3) (N 0 (L 1) (L 1))) (N 1 (L 1) (L 3))) (N 2 (N 1 (L 1) (L 3)) (N 1 (L 1) (L 1)))) (N 0 (N 2 (N 1 (N 0 (L 1) (L 1)) (N 0 (L 1) (L 1))) (N 1 (L 3) (N 0 (L 1) (L 1)))) (N 2 (N 1 (L 3) (N 0 (L 1) (L 1))) (N 1 (L 1) (L 3)))))) (N 2 (N 1 (N 0 (N 2 (N 1 (N 0 (L 1) (L 1)) (N 0 (L 1) (L 1))) (N 1 (L 3) (L 3))) (N 2 (N 1 (L 3) (L 3)) (N 1 (L 1) (L 1)))) (N 0 (N 2 (N 1 (N 0 (L 1) (L 1)) (N 0 (L 3) (L 3))) (N 1 (N 0 (L 1) (L 1)) (N 0 (L 1) (L 1)))) (N 2 (N 1 (N 0 (L 1) (L 1)) (N 0 (L 1) (L 1))) (N 1 (L 3) (L 3))))) (N 1 (N 0 (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))) (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1)))) (N 0 (N 2 (N 1 (L 1) (L 3)) (N 1 (L 1) (L 1))) (N 2 (N 1 (L 1) (L 1)) (N 1 (L 1) (L 1))))))))

end CKLaneG3.S.Chunk.C_503001053043152



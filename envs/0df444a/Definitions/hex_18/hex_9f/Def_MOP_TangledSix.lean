-- Prove2me | Definitions.hex_18.hex_9f.Def_MOP_TangledSix
-- name    : MOP_TangledSix
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T08:16:29.431008+00:00
-- url     : https://prove2.me/theorems/189fc58a-1840-5fed-9321-f66c5a30a2a7
-- title:
--   The tangled sunflower code with six matched pairs
-- statement:
--   Fix the neural code on 12 labels. Its 21 words are the set of the six even labels, the set of the six odd labels, the six matched pairs from {0,1} to {10,11}, the twelve singletons, and the empty set.
-- source:
--   R. Amzi Jeffs, Embedding Dimension Phenomena in Intersection Complete Codes, arXiv:1909.13406v2 (2021-11-16), https://arxiv.org/pdf/1909.13406v2 . Definition 8.1 specialized to n=6, with every original label j replaced by j-1. This is also the code in thesis Definition 5.7.1 under the relabeling i -> 2(i-1), barred i -> 2(i-1)+1.

import Definitions.hex_bd.hex_83.Def_MOP_SimplicialLift

noncomputable section

namespace MindUploadOpen.TangledSix

open MindUploadOpen.ConvexCodes

def sixCode : Code 12 :=
  { {0, 2, 4, 6, 8, 10}, {1, 3, 5, 7, 9, 11},
    {0, 1}, {2, 3}, {4, 5}, {6, 7}, {8, 9}, {10, 11},
    {0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {10}, {11},
    ∅ }

end MindUploadOpen.TangledSix



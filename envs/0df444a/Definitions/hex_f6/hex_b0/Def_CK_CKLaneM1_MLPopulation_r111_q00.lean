-- Prove2me | Definitions.hex_f6.hex_b0.Def_CK_CKLaneM1_MLPopulation_r111_q00
-- name    : CK_CKLaneM1_MLPopulation_r111_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T18:23:32.02912+00:00
-- url     : https://prove2.me/theorems/f6b0c8ac-16c9-4a29-87b1-0d646802a3a2
-- title:
--   Courtade–Kumar proof module `CKLaneM1.MLPopulation (supergroup combine node 111) (piece 1 of 2)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM1.MLPopulation (supergroup combine node 111) (piece 1 of 2)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM1.MLPopulation (supergroup combine node 111) (piece 1 of 2)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM1.MLPopulation (supergroup combine node 111) (piece 1 of 2) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM1/MLPopulation (supergroup combine node 111) (piece 1 of 2).lean)

import Definitions.hex_31.hex_df.Def_CK_CKLaneM1_MLPopulation_s12
import Definitions.hex_d3.hex_3a.Def_CK_CKLaneM1_MLPopulation_s13


set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def allgrp_111 : List (List ℕ × LeafCert) :=
  supgrp_12 ++ supgrp_13

end CKLaneM1.ML.Population



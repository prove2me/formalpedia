-- Prove2me | Definitions.hex_06.hex_d6.Def_CK_CKLaneM1_MLPopulation_r010
-- name    : CK_CKLaneM1_MLPopulation_r010
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T16:55:11.126981+00:00
-- url     : https://prove2.me/theorems/06d649cd-fc4c-4a09-99b0-d558c56b6c35
-- title:
--   Courtade–Kumar proof module `CKLaneM1.MLPopulation (supergroup combine node 010)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM1.MLPopulation (supergroup combine node 010)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM1.MLPopulation (supergroup combine node 010)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM1.MLPopulation (supergroup combine node 010) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM1/MLPopulation (supergroup combine node 010).lean)

import Definitions.hex_6d.hex_1e.Def_CK_CKLaneM1_MLPopulation_s03
import Definitions.hex_d5.hex_7a.Def_CK_CKLaneM1_MLPopulation_s04

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def allgrp_010 : List (List ℕ × LeafCert) :=
  supgrp_03 ++ supgrp_04

theorem allgrp_010_sem : ∀ x ∈ allgrp_010, SemSS (ssBox x.1) :=
  sem_append supgrp_03_sem supgrp_04_sem

end CKLaneM1.ML.Population



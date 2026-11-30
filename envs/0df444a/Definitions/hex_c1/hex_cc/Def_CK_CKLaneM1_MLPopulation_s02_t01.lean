-- Prove2me | Definitions.hex_c1.hex_cc.Def_CK_CKLaneM1_MLPopulation_s02_t01
-- name    : CK_CKLaneM1_MLPopulation_s02_t01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T11:55:56.425204+00:00
-- url     : https://prove2.me/theorems/c1cc8547-ba9d-4736-bff3-c6456be35058
-- title:
--   Courtade–Kumar proof module `CKLaneM1.ML.Population (supergroup 02 tree 01)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM1.ML.Population (supergroup 02 tree 01)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM1.ML.Population (supergroup 02 tree 01)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM1.ML.Population (supergroup 02 tree 01) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM1/ML/Population (supergroup 02 tree 01).lean)

import Definitions.hex_30.hex_5e.Def_CK_CKLaneM1_MLPopulation_h018
import Definitions.hex_32.hex_8e.Def_CK_CKLaneM1_MLPopulation_h019

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def sgt_02_01 : List (List ℕ × LeafCert) :=
  leafgrp_018 ++ leafgrp_019

theorem sgt_02_01_sem : ∀ x ∈ sgt_02_01, SemSS (ssBox x.1) :=
  sem_append leafgrp_018_sem leafgrp_019_sem

end CKLaneM1.ML.Population



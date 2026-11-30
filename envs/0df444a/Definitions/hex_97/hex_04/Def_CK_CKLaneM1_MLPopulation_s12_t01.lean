-- Prove2me | Definitions.hex_97.hex_04.Def_CK_CKLaneM1_MLPopulation_s12_t01
-- name    : CK_CKLaneM1_MLPopulation_s12_t01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T10:50:52.18898+00:00
-- url     : https://prove2.me/theorems/9704428a-8dec-4b92-b648-218acd2d6e27
-- title:
--   Courtade–Kumar proof module `CKLaneM1.ML.Population (supergroup 12 tree 01)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM1.ML.Population (supergroup 12 tree 01)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM1.ML.Population (supergroup 12 tree 01)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM1.ML.Population (supergroup 12 tree 01) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM1/ML/Population (supergroup 12 tree 01).lean)

import Definitions.hex_bf.hex_72.Def_CK_CKLaneM1_MLPopulation_h098
import Definitions.hex_52.hex_c0.Def_CK_CKLaneM1_MLPopulation_h099

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def sgt_12_01 : List (List ℕ × LeafCert) :=
  leafgrp_098 ++ leafgrp_099

theorem sgt_12_01_sem : ∀ x ∈ sgt_12_01, SemSS (ssBox x.1) :=
  sem_append leafgrp_098_sem leafgrp_099_sem

end CKLaneM1.ML.Population



-- Prove2me | Definitions.hex_7d.hex_d5.Def_CK_CKLaneM1_MLPopulation_s03_t00
-- name    : CK_CKLaneM1_MLPopulation_s03_t00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T10:33:19.896766+00:00
-- url     : https://prove2.me/theorems/7dd5b283-f556-4f41-aaec-1763fec2b33c
-- title:
--   Courtade–Kumar proof module `CKLaneM1.ML.Population (supergroup 03 tree 00)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM1.ML.Population (supergroup 03 tree 00)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM1.ML.Population (supergroup 03 tree 00)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM1.ML.Population (supergroup 03 tree 00) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM1/ML/Population (supergroup 03 tree 00).lean)

import Definitions.hex_59.hex_20.Def_CK_CKLaneM1_MLPopulation_h024
import Definitions.hex_66.hex_43.Def_CK_CKLaneM1_MLPopulation_h025

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def sgt_03_00 : List (List ℕ × LeafCert) :=
  leafgrp_024 ++ leafgrp_025

theorem sgt_03_00_sem : ∀ x ∈ sgt_03_00, SemSS (ssBox x.1) :=
  sem_append leafgrp_024_sem leafgrp_025_sem

end CKLaneM1.ML.Population



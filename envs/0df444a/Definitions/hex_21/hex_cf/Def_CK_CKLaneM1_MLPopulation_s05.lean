-- Prove2me | Definitions.hex_21.hex_cf.Def_CK_CKLaneM1_MLPopulation_s05
-- name    : CK_CKLaneM1_MLPopulation_s05
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T11:46:17.528376+00:00
-- url     : https://prove2.me/theorems/21cfeb43-48dc-4af2-82dc-ced65918b0dc
-- title:
--   Courtade–Kumar proof module `CKLaneM1.ML.Population (supergroup 05 tree root)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM1.ML.Population (supergroup 05 tree root)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM1.ML.Population (supergroup 05 tree root)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM1.ML.Population (supergroup 05 tree root) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM1/ML/Population (supergroup 05 tree root).lean)

import Definitions.hex_9a.hex_1c.Def_CK_CKLaneM1_MLPopulation_s05_t0
import Definitions.hex_7e.hex_5e.Def_CK_CKLaneM1_MLPopulation_s05_t1

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def supgrp_05 : List (List ℕ × LeafCert) :=
  sgt_05_0 ++ sgt_05_1

theorem supgrp_05_sem : ∀ x ∈ supgrp_05, SemSS (ssBox x.1) :=
  sem_append sgt_05_0_sem sgt_05_1_sem

end CKLaneM1.ML.Population



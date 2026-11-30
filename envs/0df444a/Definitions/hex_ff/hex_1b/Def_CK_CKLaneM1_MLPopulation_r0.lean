-- Prove2me | Definitions.hex_ff.hex_1b.Def_CK_CKLaneM1_MLPopulation_r0
-- name    : CK_CKLaneM1_MLPopulation_r0
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T03:56:07.264917+00:00
-- url     : https://prove2.me/theorems/ff1bd369-9b4b-4a66-aaed-721f2c04b94f
-- title:
--   Courtade–Kumar proof module `CKLaneM1.MLPopulation (supergroup combine node 0)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM1.MLPopulation (supergroup combine node 0)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM1.MLPopulation (supergroup combine node 0)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM1.MLPopulation (supergroup combine node 0) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM1/MLPopulation (supergroup combine node 0).lean)

import Definitions.hex_55.hex_7b.Def_CK_CKLaneM1_MLPopulation_r0_q00

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
theorem allgrp_0_sem : ∀ x ∈ allgrp_0, SemSS (ssBox x.1) :=
  sem_append allgrp_00_sem allgrp_01_sem

end CKLaneM1.ML.Population



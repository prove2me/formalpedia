-- Prove2me | Definitions.hex_d5.hex_95.Def_CK_CKLaneM1_MLPopulation_h104
-- name    : CK_CKLaneM1_MLPopulation_h104
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T03:11:59.612835+00:00
-- url     : https://prove2.me/theorems/d595071b-662b-4ad6-95fa-f7f6ee76247c
-- title:
--   Courtade–Kumar proof module `CKLaneM1.MLPopulation (proof part: shard group)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM1.MLPopulation (proof part: shard group)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM1.MLPopulation (proof part: shard group)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM1.MLPopulation (proof part: shard group) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM1/MLPopulation (proof part: shard group).lean)

import Definitions.hex_b6.hex_7c.Def_CK_CKLaneM1_MLPopulation_q00_q00
import Definitions.hex_a0.hex_9f.Def_CK_CKLaneM1_Pop_S0396__4
set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def leafgrp_104 : List (List ℕ × LeafCert) :=
  Pop.S0396.leaves ++ (Pop.S0397.leaves ++ (Pop.S0398.leaves ++ (Pop.S0399.leaves)))

theorem leafgrp_104_sem : ∀ x ∈ leafgrp_104, SemSS (ssBox x.1) :=
  sem_append Pop.S0396.sem (sem_append Pop.S0397.sem (sem_append Pop.S0398.sem (Pop.S0399.sem)))

end CKLaneM1.ML.Population



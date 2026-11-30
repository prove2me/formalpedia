-- Prove2me | Definitions.hex_ad.hex_04.Def_CK_CKLaneM1_MLPopulation_h084
-- name    : CK_CKLaneM1_MLPopulation_h084
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T07:10:14.362978+00:00
-- url     : https://prove2.me/theorems/ad048669-7a83-4a49-b90e-73122117301c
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
import Definitions.hex_96.hex_ce.Def_CK_CKLaneM1_Pop_S0331__5
set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def leafgrp_084 : List (List ℕ × LeafCert) :=
  Pop.S0331.leaves ++ (Pop.S0332.leaves ++ (Pop.S0333.leaves ++ (Pop.S0334.leaves ++ (Pop.S0335.leaves))))

theorem leafgrp_084_sem : ∀ x ∈ leafgrp_084, SemSS (ssBox x.1) :=
  sem_append Pop.S0331.sem (sem_append Pop.S0332.sem (sem_append Pop.S0333.sem (sem_append Pop.S0334.sem (Pop.S0335.sem))))

end CKLaneM1.ML.Population



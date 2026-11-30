-- Prove2me | Definitions.hex_da.hex_ea.Def_CK_CKLaneM1_MLPopulation_h107
-- name    : CK_CKLaneM1_MLPopulation_h107
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T00:21:08.677743+00:00
-- url     : https://prove2.me/theorems/daea14be-53e8-4542-89aa-19addd71cbc0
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
import Definitions.hex_f6.hex_0d.Def_CK_CKLaneM1_Pop_S0408__5
set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def leafgrp_107 : List (List ℕ × LeafCert) :=
  Pop.S0408.leaves ++ (Pop.S0409.leaves ++ (Pop.S0410.leaves ++ (Pop.S0411.leaves ++ (Pop.S0412.leaves))))

theorem leafgrp_107_sem : ∀ x ∈ leafgrp_107, SemSS (ssBox x.1) :=
  sem_append Pop.S0408.sem (sem_append Pop.S0409.sem (sem_append Pop.S0410.sem (sem_append Pop.S0411.sem (Pop.S0412.sem))))

end CKLaneM1.ML.Population



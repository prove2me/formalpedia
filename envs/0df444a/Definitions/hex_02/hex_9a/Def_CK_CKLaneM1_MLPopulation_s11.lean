-- Prove2me | Definitions.hex_02.hex_9a.Def_CK_CKLaneM1_MLPopulation_s11
-- name    : CK_CKLaneM1_MLPopulation_s11
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T08:26:00.591487+00:00
-- url     : https://prove2.me/theorems/029a6d58-6885-427b-91cb-b11683eac67b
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

import Definitions.hex_97.hex_25.Def_CK_CKLaneM1_MLPopulation_h088
import Definitions.hex_8d.hex_f1.Def_CK_CKLaneM1_MLPopulation_h089
import Definitions.hex_dd.hex_6e.Def_CK_CKLaneM1_MLPopulation_h090
import Definitions.hex_c0.hex_5a.Def_CK_CKLaneM1_MLPopulation_h091
import Definitions.hex_9a.hex_f3.Def_CK_CKLaneM1_MLPopulation_h092
import Definitions.hex_2e.hex_6a.Def_CK_CKLaneM1_MLPopulation_h093
import Definitions.hex_69.hex_7d.Def_CK_CKLaneM1_MLPopulation_h094
import Definitions.hex_5e.hex_1b.Def_CK_CKLaneM1_MLPopulation_h095
set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def supgrp_11 : List (List ℕ × LeafCert) :=
  leafgrp_088 ++ (leafgrp_089 ++ (leafgrp_090 ++ (leafgrp_091 ++ (leafgrp_092 ++ (leafgrp_093 ++ (leafgrp_094 ++ (leafgrp_095)))))))

theorem supgrp_11_sem : ∀ x ∈ supgrp_11, SemSS (ssBox x.1) :=
  sem_append leafgrp_088_sem (sem_append leafgrp_089_sem (sem_append leafgrp_090_sem (sem_append leafgrp_091_sem (sem_append leafgrp_092_sem (sem_append leafgrp_093_sem (sem_append leafgrp_094_sem (leafgrp_095_sem)))))))

end CKLaneM1.ML.Population



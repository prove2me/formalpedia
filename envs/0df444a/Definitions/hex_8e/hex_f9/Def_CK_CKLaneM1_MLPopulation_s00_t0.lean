-- Prove2me | Definitions.hex_8e.hex_f9.Def_CK_CKLaneM1_MLPopulation_s00_t0
-- name    : CK_CKLaneM1_MLPopulation_s00_t0
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T11:17:17.955785+00:00
-- url     : https://prove2.me/theorems/8ef9fe35-0a42-470a-aac4-3985216dca94
-- title:
--   Courtade–Kumar proof module `CKLaneM1.ML.Population (supergroup 00 tree 0)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM1.ML.Population (supergroup 00 tree 0)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM1.ML.Population (supergroup 00 tree 0)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM1.ML.Population (supergroup 00 tree 0) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM1/ML/Population (supergroup 00 tree 0).lean)

import Definitions.hex_56.hex_6a.Def_CK_CKLaneM1_MLPopulation_s00_t00
import Definitions.hex_4c.hex_02.Def_CK_CKLaneM1_MLPopulation_s00_t01

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def sgt_00_0 : List (List ℕ × LeafCert) :=
  sgt_00_00 ++ sgt_00_01

theorem sgt_00_0_sem : ∀ x ∈ sgt_00_0, SemSS (ssBox x.1) :=
  sem_append sgt_00_00_sem sgt_00_01_sem

end CKLaneM1.ML.Population



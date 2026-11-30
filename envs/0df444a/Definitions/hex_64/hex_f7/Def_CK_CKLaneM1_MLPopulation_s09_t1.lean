-- Prove2me | Definitions.hex_64.hex_f7.Def_CK_CKLaneM1_MLPopulation_s09_t1
-- name    : CK_CKLaneM1_MLPopulation_s09_t1
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T11:09:09.544184+00:00
-- url     : https://prove2.me/theorems/64f76482-2694-4154-a949-e86f89705278
-- title:
--   Courtade–Kumar proof module `CKLaneM1.ML.Population (supergroup 09 tree 1)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM1.ML.Population (supergroup 09 tree 1)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM1.ML.Population (supergroup 09 tree 1)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM1.ML.Population (supergroup 09 tree 1) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM1/ML/Population (supergroup 09 tree 1).lean)

import Definitions.hex_ed.hex_47.Def_CK_CKLaneM1_MLPopulation_s09_t10
import Definitions.hex_ce.hex_e0.Def_CK_CKLaneM1_MLPopulation_s09_t11

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneM1.ML.Population
open CKLaneM1.ML
def sgt_09_1 : List (List ℕ × LeafCert) :=
  sgt_09_10 ++ sgt_09_11

theorem sgt_09_1_sem : ∀ x ∈ sgt_09_1, SemSS (ssBox x.1) :=
  sem_append sgt_09_10_sem sgt_09_11_sem

end CKLaneM1.ML.Population



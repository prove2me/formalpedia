-- Prove2me | Definitions.hex_bc.hex_62.Def_CK_CKLaneN1b_Fleet_S0067
-- name    : CK_CKLaneN1b_Fleet_S0067
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T17:53:55.126592+00:00
-- url     : https://prove2.me/theorems/bc622313-8ab0-4853-93b4-05e6a1ebad64
-- title:
--   Courtade–Kumar proof module `CKLaneN1b.Fleet.S0067` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN1b.Fleet.S0067` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN1b.Fleet.S0067` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN1b.Fleet.S0067 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN1b/Fleet/S0067.lean)

import Definitions.hex_e6.hex_ca.Def_CK_CKLaneN1b_Fleet_S0067_q02



/-! Lane N1b fleet shard S0067 (v2): 1 archived leaves, 380 cells (DFS order).
One kernel theorem per leaf (or per <= 16-cell subtree of a large leaf, recombined by
`sem_splitA/B/T`); every cell is its own declaration. -/

namespace CKLaneN1b.Fleet.S0067

open CKLaneN1b

theorem sem : ∀ p ∈ paths, Sem (boxOf p) := by
  unfold paths
  exact List.forall_mem_cons.mpr ⟨s0, List.forall_mem_nil _⟩

end CKLaneN1b.Fleet.S0067



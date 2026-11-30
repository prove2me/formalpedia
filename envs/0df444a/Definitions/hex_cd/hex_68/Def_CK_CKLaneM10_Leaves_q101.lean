-- Prove2me | Definitions.hex_cd.hex_68.Def_CK_CKLaneM10_Leaves_q101
-- name    : CK_CKLaneM10_Leaves_q101
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T04:30:53.229688+00:00
-- url     : https://prove2.me/theorems/cd68f700-3d1d-4811-ba43-59077c599926
-- title:
--   Courtade–Kumar proof module `CKLaneM10.Leaves (piece 2 of 3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM10.Leaves (piece 2 of 3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM10.Leaves (piece 2 of 3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM10.Leaves (piece 2 of 3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM10/Leaves (piece 2 of 3).lean)

import Definitions.hex_71.hex_6c.Def_CK_CKLaneM10_Leaves_q100

namespace CKLaneM10.Leaves
open CKLaneD CKLaneM10
/-- MAIN (Lane G interface): every archived `global_feasible_split` leaf, full physical image. -/
theorem feasibleSplit_leaves_sem :
    ∀ q ∈ ArchTree.archTree.leaves, q.2 = 3 → SemUVT (uvtBox q.1) := by
  intro q hq h3
  have hmem : q.1 ∈ fsPaths :=
    List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [h3]⟩, rfl⟩
  rw [fsPaths_eq] at hmem
  obtain ⟨x, hx, hxq⟩ := List.mem_map.mp hmem
  rw [← hxq]
  exact allLeaves_sem x hx

end CKLaneM10.Leaves



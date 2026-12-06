-- Prove2me | Definitions.hex_69.hex_fb.Def_Tile_Blocks_Content
-- name    : Tile_Blocks_Content
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:05:18.967413+00:00
-- url     : https://prove2.me/theorems/69fb2651-ff16-4aa1-bb8a-6f7f38ae95b4
-- title:
--   Tile.Blocks.Content
-- statement:
--   Finite macroblock contents.
--
--   Definition layer of module `Tile.Blocks.Content` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Blocks/Content.lean

import Definitions.hex_2e.hex_f5.Def_Tile_Blocks_Index
import Definitions.hex_f3.hex_e8.Def_Tile_Assembly_GridConfiguration_part2
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Definitions.hex_d9.hex_ed.Def_Tile_Assembly_Omega
import Definitions.hex_d7.hex_3e.Def_Tile_Geometry_Reachability_part2
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

namespace Tile

namespace Blocks

/-- The finite pattern visible inside one macroblock. -/
abbrev Content (d : ℕ) (scale : ℕ+) (payload : Type*) :=
  Configuration (Offset d scale) payload

/-- Extract one aligned finite macroblock from a physical configuration. -/
def extract {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d) : Content d scale payload := fun r =>
  c (cellOf scale q r)

@[simp]
theorem extract_apply {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d) (r : Offset d scale) :
    extract scale c q r = c (cellOf scale q r) := rfl

/-- A block is nonempty exactly when the physical configuration occupies a
cell in its finite cell set. -/
theorem extract_support_nonempty_iff {d : ℕ} {payload : Type*}
    (scale : ℕ+) (c : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d) :
    (extract scale c q).support.Nonempty ↔
      ∃ p, p ∈ cells scale q ∧ p ∈ c.support := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨cellOf scale q r, ?_, ?_⟩
    · exact (mem_cells_iff scale q _).mpr (blockIndex_cellOf scale q r)
    · exact hr
  · rintro ⟨p, hpBlock, hpSupport⟩
    have hq : blockIndex scale p = q :=
      (mem_cells_iff scale q p).mp hpBlock
    refine ⟨offset scale p, ?_⟩
    change c (cellOf scale q (offset scale p)) ≠ none
    rw [← hq, cellOf_address]
    exact hpSupport

end Blocks

namespace Configuration.OmegaChain

end Configuration.OmegaChain

end Tile



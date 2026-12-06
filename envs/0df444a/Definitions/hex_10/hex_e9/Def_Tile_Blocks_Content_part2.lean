-- Prove2me | Definitions.hex_10.hex_e9.Def_Tile_Blocks_Content_part2
-- name    : Tile_Blocks_Content_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:29:35.359083+00:00
-- url     : https://prove2.me/theorems/10e97640-4b6d-4a34-85be-055749ce89c5
-- title:
--   Tile.Blocks.Content (part 2)
-- statement:
--   Finite macroblock contents.
--
--   Part 2 of the definition layer of module `Tile.Blocks.Content` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Blocks/Content.lean

import Definitions.hex_69.hex_fb.Def_Tile_Blocks_Content
import Definitions.hex_ff.hex_fc.Def_Tile_Assembly_Omega_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Tile

namespace Blocks

/-- Physical subconfiguration extension induces pointwise block-content
extension. -/
theorem extract_mono {d : ℕ} {payload : Type*} (scale : ℕ+)
    {small large : Configuration (Geometry.Position d) payload}
    (hsub : Configuration.IsSubconfiguration small large)
    (q : Geometry.Position d) :
    Configuration.IsSubconfiguration (extract scale small q)
      (extract scale large q) := by
  intro r value hvalue
  exact hsub (cellOf scale q r) value hvalue

/-- Two physical configurations that agree throughout a macroblock have the
same extracted block content. -/
theorem extract_eq_of_eq_on_cells {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c c' : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d)
    (h : ∀ p ∈ cells scale q, c p = c' p) :
    extract scale c q = extract scale c' q := by
  funext r
  exact h (cellOf scale q r)
    ((mem_cells_iff scale q _).2 (blockIndex_cellOf scale q r))

/-- Placing a cell outside a macroblock leaves that block's extracted content
literally unchanged. -/
theorem extract_place_of_blockIndex_ne {d : ℕ} {payload : Type*}
    (scale : ℕ+) (c : Configuration (Geometry.Position d) payload)
    (p : Geometry.Position d) (value : payload) (q : Geometry.Position d)
    (hblock : blockIndex scale p ≠ q) :
    extract scale (c.place p value) q = extract scale c q := by
  funext offset
  rw [extract_apply, extract_apply]
  have hcell : cellOf scale q offset ≠ p := by
    intro heq
    apply hblock
    have hindex := congrArg (blockIndex scale) heq
    simpa using hindex.symm
  exact Configuration.place_of_ne c value hcell

end Blocks

namespace Configuration.OmegaChain

/-- Every fixed macroblock of an immutable omega chain stabilizes exactly at
one finite stage.  This is the K9 finite-region theorem specialized through
the Euclidean block partition. -/
theorem extract_eventually_eq_limit
    {d : ℕ} {payload : Type*}
    (chain : Configuration.OmegaChain (Geometry.Position d) payload)
    (scale : ℕ+) (q : Geometry.Position d) :
    ∃ N, ∀ n, N ≤ n →
      Blocks.extract scale (chain.state n) q =
        Blocks.extract scale chain.limit q := by
  rcases chain.finite_eventually_eq_limit (Blocks.cells scale q) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  funext r
  exact hN n hn (Blocks.cellOf scale q r)
    ((Blocks.mem_cells_iff scale q _).mpr
      (Blocks.blockIndex_cellOf scale q r))

end Configuration.OmegaChain

end Tile



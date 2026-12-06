-- Prove2me | Definitions.hex_7d.hex_eb.Def_Tile_Blocks_Representation_part2
-- name    : Tile_Blocks_Representation_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:35:51.035991+00:00
-- url     : https://prove2.me/theorems/7debe714-c8fd-4135-9bf4-450a003e1868
-- title:
--   Tile.Blocks.Representation (part 2)
-- statement:
--   Monotone macroblock representations.
--
--   Part 2 of the definition layer of module `Tile.Blocks.Representation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Blocks/Representation.lean

import Definitions.hex_16.hex_bc.Def_Tile_Blocks_Representation
import Definitions.hex_10.hex_e9.Def_Tile_Blocks_Content_part2
import Definitions.hex_5b.hex_02.Def_Tile_Assembly_Configuration_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Tile

namespace Blocks

namespace Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-- Extending a simulator configuration can never change an already decoded
target tile. -/
theorem represented_mono
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large) :
    Configuration.IsSubconfiguration (R.represented slice small)
      (R.represented slice large) := by
  intro q target htarget
  exact R.valid (extract_mono scale hsub (slice.embed q)) htarget

/-- Applying a valid representation pointwise to an immutable simulator chain
again gives an immutable target chain. -/
def representedOmega
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile) :
    Configuration.OmegaChain (Geometry.Position targetDim) targetTile where
  state n := R.represented slice (chain.state n)
  mono_succ n := R.represented_mono slice (chain.mono_succ n)

/-- A valid finite-block representation preserves the pointwise omega limit
exactly.  The nontrivial direction uses finite stabilization of each sampled
macroblock; no continuity assumption is added to the decoder. -/
theorem representedOmega_limit
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile) :
    (R.representedOmega slice chain).limit =
      R.represented slice chain.limit := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply (R.representedOmega slice chain).limit_least
    intro n
    exact R.represented_mono slice (chain.stage_le_limit n)
  · intro q target htarget
    rcases chain.extract_eventually_eq_limit scale (slice.embed q) with ⟨N, hN⟩
    have hstage :
        R.represented slice (chain.state N) q = some target := by
      change R.decode (extract scale (chain.state N) (slice.embed q)) = some target
      rw [hN N (Nat.le_refl N)]
      exact htarget
    exact (R.representedOmega slice chain).stage_le_limit N q target hstage

end Representation

end Blocks

end Tile



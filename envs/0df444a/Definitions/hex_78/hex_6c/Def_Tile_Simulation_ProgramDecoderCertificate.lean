-- Prove2me | Definitions.hex_78.hex_6c.Def_Tile_Simulation_ProgramDecoderCertificate
-- name    : Tile_Simulation_ProgramDecoderCertificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:19:35.890689+00:00
-- url     : https://prove2.me/theorems/786c8803-bf72-4097-b36b-c59c869603c5
-- title:
--   Tile.Simulation.ProgramDecoderCertificate
-- statement:
--   Reflected certificates for program decoder tables.
--
--   Definition layer of module `Tile.Simulation.ProgramDecoderCertificate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/ProgramDecoderCertificate.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_81.hex_95.Def_Tile_Simulation_ProgramData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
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

namespace Simulation

namespace ProgramData

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- Interpret one raw table output exactly as `decodeBlock` does. -/
def decodeOutput {targetDim : ℕ} (code : CanonicalTargetCode targetDim) :
    Option ℕ → Option (TileType targetDim (GluePort code.Label))
  | none => none
  | some targetId =>
      if h : targetId < code.tiles.length then
        some (code.decodeTile (code.tiles[targetId]'h))
      else none

/-- Interpret the table cell at one finite rank. -/
def decodeAtRank (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (rank : Fin (index.tableLength program.scale)) :
    Option (TileType targetDim (GluePort code.Label)) :=
  decodeOutput code (program.decoder.getD rank.1 none)

/-- The mixed-radix rank together with its canonical bound. -/
def blockRankFin (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label))) :
    Fin (index.tableLength scale) :=
  finFunctionFinEquiv fun cell : Fin ((scale : ℕ) ^ d) =>
    index.symbolOf (content (finFunctionFinEquiv.symm cell))

/-- Recover the complete symbol vector from a table rank. -/
def symbolsAtRank (index : PlatformTileIndex platform) (scale : ℕ+)
    (rank : Fin (index.tableLength scale)) :
    Fin ((scale : ℕ) ^ d) → Fin (index.tileCount + 1) :=
  finFunctionFinEquiv.symm rank

/-- Rank `large` extends rank `small` when every nonzero small symbol is
preserved.  Zero represents either vacancy or foreign occupancy and may grow
to any platform symbol. -/
def RankExtends (index : PlatformTileIndex platform) (scale : ℕ+)
    (small large : Fin (index.tableLength scale)) : Prop :=
  ∀ cell, symbolsAtRank index scale small cell = 0 ∨
    symbolsAtRank index scale large cell =
      symbolsAtRank index scale small cell

/-- The exact finite table condition needed for decoder monotonicity. -/
def RankMonotone (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) : Prop :=
  ∀ small large : Fin (index.tableLength program.scale),
    RankExtends index program.scale small large →
      decodeAtRank program index code small = none ∨
        decodeAtRank program index code large =
          decodeAtRank program index code small

instance rankMonotoneDecidable (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) :
    Decidable (RankMonotone program index code) := by
  unfold RankMonotone RankExtends
  infer_instance

/-- Canonically realize a table rank as physical content: symbol zero is
vacant and a successor symbol contains the corresponding indexed platform
tile. -/
def contentOfRank (index : PlatformTileIndex platform) (scale : ℕ+)
    (rank : Fin (index.tableLength scale)) :
    Blocks.Content d scale (TileType d (GluePort Label)) := fun offset =>
  Fin.cases none (fun tileId => some (index.tileOf tileId))
    (symbolsAtRank index scale rank (finFunctionFinEquiv offset))

end ProgramData

end Simulation

end Tile



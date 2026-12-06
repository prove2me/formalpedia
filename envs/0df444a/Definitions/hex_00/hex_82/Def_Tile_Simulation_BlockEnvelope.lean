-- Prove2me | Definitions.hex_00.hex_82.Def_Tile_Simulation_BlockEnvelope
-- name    : Tile_Simulation_BlockEnvelope
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:28:05.647633+00:00
-- url     : https://prove2.me/theorems/008221ba-7ad6-4bc7-b225-9461575e74d7
-- title:
--   Tile.Simulation.BlockEnvelope
-- statement:
--   The block envelope of a planar target seed, and a decidable realization test.
--
--   Definition layer of module `Tile.Simulation.BlockEnvelope` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/BlockEnvelope.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_5a.hex_0e.Def_Tile_Simulation_SeedListReplay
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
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

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace BlockEnvelope

open ATAM Geometry SeedListReplay

universe v

noncomputable section

/-- The planar projection code of a code. -/
def code2 (c : List ℤ) : List ℤ := [c.getD 0 0, c.getD 1 0]

/-- The block code of a planar code under the slice `q ↦ (q₀, q₁, 0)`. -/
def embedC (c : List ℤ) : List ℤ := [c.getD 0 0, c.getD 1 0, 0]

/-- The neighbouring block code across a direction. -/
def shiftC (b : List ℤ) (e : Direction 3) : List ℤ :=
  List.ofFn fun i : Fin 3 => e.step i + b.getD i 0

/-- The envelope blocks of a target seed. -/
def blocksC (seed : List (PositionCode × ℕ)) : List (List ℤ) :=
  [0, 0, 0] :: seed.flatMap fun e =>
    embedC e.1.coords :: (dirs 3).map (shiftC (embedC e.1.coords))

/-- Cell `k` (mixed radix `m`) of the block with code `b`. -/
def cellC (m : ℕ) (b : List ℤ) (k : ℕ) : List ℤ :=
  List.ofFn fun i : Fin 3 => (m : ℤ) * b.getD i 0 + ((k / m ^ (i : ℕ) % m : ℕ) : ℤ)

/-- **The envelope**: every cell of every envelope block. -/
def envC (m : ℕ) (seed : List (PositionCode × ℕ)) : List (List ℤ) :=
  (blocksC seed).flatMap fun b => (List.range (m ^ 3)).map (cellC m b)

/-- The planar positions to be checked. -/
def targetsC (seed : List (PositionCode × ℕ)) : List (List ℤ) := (blocksC seed).map code2

/-- The position of a code. -/
abbrev posOf (d : ℕ) (c : List ℤ) : Position d := (⟨c, 0⟩ : SeedPlacementCode).position d

variable (slice : Blocks.SliceEmbedding 2 3)
  (hslice : ∀ q : Position 2, slice.embed q = ![q 0, q 1, 0])

variable {Label : Type v} [DecidableEq Label] {platform : TilePlatform 3 Label}

/-- The runtime symbol of an optional id. -/
def symF (index : PlatformTileIndex platform) (o : Option ℕ) : ℕ :=
  (index.symbolOf (o.map index.decodeTileId)).val

/-- The runtime symbol of a listed cell. -/
def symL (index : PlatformTileIndex platform) (L : List SeedPlacementCode) (c : List ℤ) : ℕ :=
  symF index ((lookupAt 3 L ⟨c, 0⟩).map SeedPlacementCode.tileId)

/-- Partial mixed-radix rank of a block of a list. -/
def rankUpTo (index : PlatformTileIndex platform) (m : ℕ) (L : List SeedPlacementCode)
    (b : List ℤ) (M : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k acc => acc + symL index L (cellC m b k) * (index.tileCount + 1) ^ k) M

/-- The block rank of a block of a list. -/
def rankL (index : PlatformTileIndex platform) (m : ℕ) (L : List SeedPlacementCode)
    (b : List ℤ) : ℕ :=
  rankUpTo index m L b (m ^ 3)

/-- The target seed id at a planar code. -/
def seedIdAt (code : CanonicalTargetCode 2) (q : List ℤ) : Option ℕ :=
  (code.seed.find? fun e => samePos 2 ⟨e.1.coords, 0⟩ ⟨q, 0⟩).map Prod.snd

/-- **The realization test.** -/
def accept (index : PlatformTileIndex platform) (m : ℕ) (row : ℕ → Option ℕ)
    (code : CanonicalTargetCode 2) (L : List SeedPlacementCode) : Bool :=
  (targetsC code.seed).all (fun q => decide (row (rankL index m L (embedC q)) = seedIdAt code q)) &&
    L.all fun e => (envC m code.seed).any fun x =>
      decide (x = List.ofFn fun i : Fin 3 => e.coords.getD i 0)

end

end BlockEnvelope

end Simulation

end Tile



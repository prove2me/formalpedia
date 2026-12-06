-- Prove2me | Definitions.hex_59.hex_41.Def_Tile_Construction_Seed_MacroSeedValid
-- name    : Tile_Construction_Seed_MacroSeedValid
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:32:02.855028+00:00
-- url     : https://prove2.me/theorems/59412731-b328-4d37-82bd-1ff7d8ce3278
-- title:
--   Tile.Construction.Seed.MacroSeedValid
-- statement:
--   P13: the R5 macroseed program is a valid seed (`SeedValid index 1`), for every `n`.
--
--   Definition layer of module `Tile.Construction.Seed.MacroSeedValid` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/MacroSeedValid.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f9.hex_48.Def_Tile_Construction_Seed_MacroSeedProgram
import Definitions.hex_86.hex_fe.Def_Tile_Construction_Seed_MacroSeedGlue
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Rat.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedValid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed Tile.Simulation

open Tile.Construction.Seed.Columns (Entry physics dirOf dirIndex opp dx dy dz decodePort seedManifest cellPos colCell colTemplate)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile Reach)

open Tile.Construction.Seed.MacroSeedCensus (pos rho trunk lanePath laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (seedRelM r5SeedList r5Program posCode centreRel)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headEntry)

open Tile.Construction.Chain.RetentionHome (Lz)

/-- The quarter turn of side `k` (`comp.rot_vec`, `ρ(x,y,z) = (-y,x,z)`, applied `k` times). -/
def qt : Fin 4 → QuarterTurn
  | 0 => .zero
  | 1 => .one
  | 2 => .two
  | 3 => .three

/-- The translation part of the placement: `placeR5 n y₀ r = vOff + r`. -/
def vOff (n : ℕ) (y₀ : Position 2) : Position 3 := placeR5 n y₀ 0

/-- A seed-private tile given by its six face codes `xm, xp, ym, yp, zm, zp` (`0` blank,
`a + 1` the label `a`); the coordinate and certificate fields are unused. -/
def cE (c0 c1 c2 c3 c4 c5 : ℕ) : Entry := ⟨0, 0, 0, c0, c1, c2, c3, c4, c5, false, 0, false⟩

/-- `SEEDC`: its child, the first trunk cell, is below (`zm = SEED:zm`). -/
def seedcE : Entry := cE 0 0 0 0 5 0

/-- A trunk cell: parent above, child below (`zp = zm = SEED:zm`). -/
def trunkE : Entry := cE 0 0 0 0 5 5

/-- The hub: parent above (`zp = SEED:zm`), a child face `D_k = ρᵏ(yp)` carrying
`SEED:D_k` for each active side (`D_0 = yp`, `D_1 = xm`, `D_2 = ym`, `D_3 = xp`). -/
def hubE (mask : Fin 4 → Bool) : Entry :=
  cE (if mask 1 then 1 else 0) (if mask 3 then 2 else 0) (if mask 2 then 3 else 0)
    (if mask 0 then 4 else 0) 0 5

/-- A north-leg lane cell (`ym = yp = SEED:yp`). -/
def northE : Entry := cE 0 0 4 4 0 0

/-- The turn `(0, Yb, -32)`: parent south, child west. -/
def turnE : Entry := cE 1 0 4 0 0 0

/-- A west-leg lane cell (`xp = xm = SEED:xm`). -/
def westE : Entry := cE 1 1 0 0 0 0

/-- The corner `(Xb, Yb, -32)`: parent east, child above. -/
def cornerE : Entry := cE 0 1 0 0 0 6

/-- A riser cell (`zm = zp = SEED:zp`); the riser top's child is the branch head. -/
def riserE : Entry := cE 0 0 0 0 6 6

/-- Trunk cell `j` (`z = -15 - j`); the last one (`j = 17`, `z = -32`) is the hub. -/
def trunkT (mask : Fin 4 → Bool) (j : ℕ) : Entry := if j = 17 then hubE mask else trunkE

/-- North-leg cell `j` (`y = j + 1`); the last one is the turn. -/
def northT (n : ℕ) (j : ℕ) : Entry := if (j : ℤ) + 1 = laneY n then turnE else northE

/-- West-leg cell `j` (`x = -(j + 1)`); the last one is the corner. -/
def westT (n : ℕ) (j : ℕ) : Entry := if (j : ℤ) + 1 = -laneX n then cornerE else westE

/-- The centre component: `SEEDC`, the trunk and the hub. -/
def centreM (mask : Fin 4 → Bool) : Manifest 3 ℕ :=
  ⟨centreRel, seedcE.tile⟩ ::
    (List.range 18).map fun j : ℕ => ⟨pos 0 0 (-15 - (j : ℤ)), (trunkT mask j).tile⟩

def northCell (n j : ℕ) : SeedCell 3 ℕ := ⟨pos 0 ((j : ℤ) + 1) (-32), (northT n j).tile⟩

def westCell (n j : ℕ) : SeedCell 3 ℕ := ⟨pos (-((j : ℤ) + 1)) (laneY n) (-32), (westT n j).tile⟩

def riserCell (n j : ℕ) : SeedCell 3 ℕ := ⟨pos (laneX n) (laneY n) (-31 + (j : ℤ)), riserE.tile⟩

/-- The side-`S` lane, cell for cell over `lanePath`. -/
def laneM (n : ℕ) : Manifest 3 ℕ :=
  (List.range (laneY n).toNat).map (northCell n) ++
    (List.range (-laneX n).toNat).map (westCell n) ++ (List.range 38).map (riserCell n)

/-- The side-`S` residue branch. -/
abbrev resM (n : ℕ) (w : List Bool) : Manifest 3 ℕ := seedManifest branchTemplates (resOrigin n) w

/-- Its positions. -/
abbrev resPos (n : ℕ) (w : List Bool) : List (Position 3) := (resM n w).map (·.position)

/-- One side-`S` piece: the lane and the residue branch. -/
def pieceM (n : ℕ) (w : List Bool) : Manifest 3 ℕ := laneM n ++ resM n w

/-- The side label map: private `SEED:d ↦ (ρᵏ d, 0)`, runtime `a ↦ (a, sideIdx k)`.
Branch `k` is turned by `qt k = rhoPow (sideIdx k)` and serves the edge `(y₀, sideIdx k)`,
so its runtime labels carry the frame tag of the side it serves (seed odd-branch repair,
`.tilecc/plans/SEED-ODD-BRANCH-REPAIR.md`, option a1; on the even sides `sideIdx k = k`). -/
def sideLabel (k : Fin 4) (a : ℕ) : ℕ × Fin 4 :=
  if a < 6 then (dirIndex ((qt k).rotateDirection (dirOf a)), 0)
  else (a, Tile.Construction.Seed.MacroSeedLane.sideIdx k)

/-- The side-`S` key tiles. -/
def laneTiles : List Tile.Construction.Seed.Columns.PTile :=
  [northE.tile, turnE.tile, westE.tile, cornerE.tile, riserE.tile]

/-- A side-`S` key: a lane tile or a residue-template tile. -/
def SideKey (t : Tile.Construction.Seed.Columns.PTile) : Prop :=
  t ∈ laneTiles ∨ t ∈ Tile.Construction.Seed.Columns.tileSet branchTemplates

/-- The centre key tiles for the mask. -/
def centreTiles (mask : Fin 4 → Bool) : List Tile.Construction.Seed.Columns.PTile :=
  [seedcE.tile, trunkE.tile, (hubE mask).tile]

/-- The four side regions, after the turn `ρᵏ`. -/
def Quad : Fin 4 → Position 3 → Prop
  | 0, p => p 0 ≤ 0 ∧ 1 ≤ p 1
  | 1, p => p 0 ≤ -1 ∧ p 1 ≤ 0
  | 2, p => 0 ≤ p 0 ∧ p 1 ≤ -1
  | 3, p => 1 ≤ p 0 ∧ 0 ≤ p 1

/-- The side cells of `seedRelM`. -/
abbrev sides (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool) : List (Position 3) :=
  (List.finRange 4).flatMap fun k =>
    if mask k then (lanePath n ++ resPos n (words k)).map (rho k) else []

section Centre

variable (mask : Fin 4 → Bool) (hC : ((centreM mask).map SeedCell.position).Nodup)

include hC

end Centre

section Piece

variable (n : ℕ) (w : List Bool) (hP : ((pieceM n w).map SeedCell.position).Nodup)

include hP

/-- The lane's root: its first cell `(0, 1, -32)`, the hub's child. -/
abbrev lane1 : Position 3 := pos 0 1 (-32)

end Piece

section Platform

variable {L : Type} [DecidableEq L]

/-- **The emitted macroseed manifest**: the centre component (no turn, labels
`sideLabel 0`) and, per active side `k`, the side-`S` piece turned by `qt k` and relabelled
by `sideLabel k`, all translated to the seed block and mapped to the platform by `ι`. -/
def fullM (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
    (words : Fin 4 → List Bool) : Manifest 3 L :=
  movedM .zero (vOff n y₀) (ι ∘ sideLabel 0) (centreM mask) ++
    (List.finRange 4).flatMap fun k =>
      if mask k then movedM (qt k) (vOff n y₀) (ι ∘ sideLabel k) (pieceM n (words k)) else []

variable (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
  (words : Fin 4 → List Bool)

variable {ι n y₀ mask words}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)

include hlen

end Platform

/-- The hub's child direction toward side `k`. -/
abbrev hubDir (k : Fin 4) : Direction 3 := (qt k).rotateDirection (dirOf 3)

section Hub

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

variable {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}

end Hub

section Connect

variable {L : Type} [DecidableEq L] {G : GluePhysics L}
  {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hglue : ∀ a, 0 < G.strength (ι a))

include hlen hglue

/-- The placed `SEEDC`. -/
abbrev rootW (n : ℕ) (y₀ : Position 2) : Position 3 := move .zero (vOff n y₀) (pos 0 0 (-14))

end Connect

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

open Classical in
/-- The platform id of an optional tile: `idOf` when it is a platform tile, else `0`. -/
noncomputable def tidOf (index : PlatformTileIndex platform) :
    Option (PhysicalTile 3 L) → ℕ
  | some t => if h : t ∈ platform.tileSet then (index.idOf t h : ℕ) else 0
  | none => 0

/-- **The program id of the cell at signed offset `r`**: the platform index of the exact
tile the emitted manifest has at `placeR5 n y₀ r`. -/
noncomputable def r5Tid (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L) (n : ℕ)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) (r : Position 3) : ℕ :=
  tidOf index ((fullM ι n y₀ mask words).raw (placeR5 n y₀ r))

/-- **The emitted R5 program with its platform ids.** -/
noncomputable def r5ValidProgram (scalePred : ℕ) (decoder : List (Option ℕ))
    (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2)
    (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) : ProgramData :=
  r5Program scalePred decoder n y₀ mask words (r5Tid index ι n y₀ mask words centreRel)
    (r5Tid index ι n y₀ mask words)

variable {index : PlatformTileIndex platform} {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2}
  {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
  (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)

include hlen hstockC hstockS

end Program

end Tile.Construction.Seed.MacroSeedValid



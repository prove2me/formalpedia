-- Prove2me | Definitions.hex_b0.hex_d2.Def_Tile_Construction_Native_ExecutableDecoder
-- name    : Tile_Construction_Native_ExecutableDecoder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:38:48.289923+00:00
-- url     : https://prove2.me/theorems/b0d2d6e4-d3e0-5e9e-9956-a87488fb06a4
-- title:
--   Tile.Construction.Native.ExecutableDecoder
-- statement:
--   The executable R5Star block decoder.
--
--   Definition layer of module `Tile.Construction.Native.ExecutableDecoder` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/ExecutableDecoder.lean

import Definitions.hex_57.hex_ff.Def_Tile_Simulation_PlatformSymbolTable
import Definitions.hex_64.hex_2f.Def_Tile_Construction_Native_CommonSeedSourceDecoder
import Definitions.hex_8f.hex_8e.Def_Tile_Construction_Take_Prime

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableDecoder

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Simulation.BoundedLengthSearch (firstBelow)

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The fixed platform numbering. -/
abbrev index : PlatformTileIndex Tile.Construction.Platform.Platform.platform :=
    Tile.Construction.Platform.Platform.tileIndex

open Classical in
/-- The seed-centre test of one tile. -/
def centreBit (τ : TileType 3 (GluePort String)) : Bool :=
  decide (τ = Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre)

/-- The side gate of one tile, as a number. -/
def sideCode (τ : TileType 3 (GluePort String)) : Option ℕ :=
  (Tile.Construction.Native.CommonDecoder.sideOf τ).map Fin.val

open Classical in
/-- The TAKE test of one tile on each of the four decoder sides. -/
def takeVec (τ : TileType 3 (GluePort String)) : List Bool :=
  List.ofFn fun d : Fin 4 =>
    decide (Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d)
        0 τ)

open Classical in
/-- The PASS test of one tile on each of the four decoder sides. -/
def passVec (τ : TileType 3 (GluePort String)) : List Bool :=
  List.ofFn fun d : Fin 4 =>
    decide (Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d) 0 τ)

def centreAt (symbol : ℕ) : Bool := index.readSymbol false centreBit symbol

def sideAt (symbol : ℕ) : Option ℕ := index.readSymbol none sideCode symbol

def takeAt (d symbol : ℕ) : Bool := (index.readSymbol [] takeVec symbol).getD d false

def passAt (d symbol : ℕ) : Bool := (index.readSymbol [] passVec symbol).getD d false

/-- The mixed-radix index of a block offset (the cell order of `blockRank`). -/
def cellIndex {n : ℕ} (o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n)) : ℕ :=
  (finFunctionFinEquiv o : ℕ)

def centreIdx (n : ℕ) : ℕ := cellIndex (Tile.Construction.Model.Repr.centerOff n)

/-- The SELECT station of side `d`, site `k`; `0` outside the decoder's range
(never read there). -/
def stationIdx (n d k : ℕ) : ℕ :=
  if h : d < 4 ∧ k < Tile.Construction.Select.Sites.siteCount n then
    cellIndex (Tile.Construction.Select.Sites.station n ⟨d, h.1⟩ k)
  else 0

/-- Half the block side as a natural number. -/
def half (n : ℕ) : ℕ := Tile.Construction.Model.Scale.scaleR5 n / 2

/-- Closed formula of the centre index: the centre cell is `(0, 0, -14)`. -/
def centreFormula (n : ℕ) : ℕ :=
  half n + half n * Tile.Construction.Model.Scale.scaleR5 n + (half n - 14) *
      Tile.Construction.Model.Scale.scaleR5 n ^ 2

/-- The bit station of site `k`. -/
def bitOf (n k : ℕ) : ℕ := Tile.Construction.Select.Sites.siteBit n
    (Tile.Construction.Model.Scale.widths n).1 k

/-- The two in-plane coordinates of station `k` on side `d`, shifted by the
half block side: `x = 32·bit − (32L + 17)`, `y = 17 − a`, rotated `d`
quarter turns. -/
def stationX (n d k : ℕ) : ℕ :=
  let h := half n
  let X := 32 * Tile.Construction.Model.Scale.wordLengthR5 n + 17
  let B := 32 * bitOf n k
  let a := Tile.Construction.Model.Scale.radiusR5 n
  bif decide (d = 0) then h + B - X else
  bif decide (d = 1) then h + 17 - a else
  bif decide (d = 2) then h + X - B else h + a - 17

def stationY (n d k : ℕ) : ℕ :=
  let h := half n
  let X := 32 * Tile.Construction.Model.Scale.wordLengthR5 n + 17
  let B := 32 * bitOf n k
  let a := Tile.Construction.Model.Scale.radiusR5 n
  bif decide (d = 0) then h + 17 - a else
  bif decide (d = 1) then h + X - B else
  bif decide (d = 2) then h + a - 17 else h + B - X

def stationFormula (n d k : ℕ) : ℕ :=
  bif decide (d < 4 ∧ k < Tile.Construction.Select.Sites.siteCount n) then
    stationX n d k + stationY n d k * Tile.Construction.Model.Scale.scaleR5 n +
      half n * Tile.Construction.Model.Scale.scaleR5 n ^ 2
  else 0

/-- `(List.range k).all` as a primitive recursive fold. -/
def allBelow (P : ℕ → Bool) (k : ℕ) : Bool :=
  (List.range k).foldr (fun j acc => P j && acc) true

/-- Commitment of site `k` on side `d` at table rank `rank`. -/
def commitB (n d rank k : ℕ) : Bool :=
  takeAt d (index.symbolAt rank (stationIdx n d k)) &&
    allBelow (fun j => passAt d (index.symbolAt rank (stationIdx n d j))) k

/-- The executable block decoder at one table rank. -/
def decodeRank (n seedId rank : ℕ) : Option ℕ :=
  bif centreAt (index.symbolAt rank (centreIdx n)) then some seedId else
    Option.casesOn (motive := fun _ => Option ℕ)
      (sideAt (index.symbolAt rank (centreIdx n))) none
      fun d => (firstBelow (commitB n d rank) (Tile.Construction.Select.Sites.siteCount n)).map
        (· % n)

/-- The target id named by the seed centre: the first seed entry's id. -/
def seedId (code : CanonicalTargetCode 2) : ℕ :=
  (code.seed.head?.getD (⟨[]⟩, 0)).2

/-- The row generator of the decoder table of one target code. -/
def row (code : CanonicalTargetCode 2) (rank : ℕ) : Option ℕ :=
  decodeRank code.tiles.length (seedId code) rank

section Agreement

variable (code : CanonicalTargetCode 2)
  (B : Blocks.Content 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)
    (TileType 3 (GluePort String)))
  (hB : UsesOnly Tile.Construction.Platform.Platform.platform.tileSet B)

end Agreement

end

end Tile.Construction.Native.ExecutableDecoder



-- Prove2me | Definitions.hex_b3.hex_54.Def_Tile_Construction_Passes_Cbp_ClosureCheck
-- name    : Tile_Construction_Passes_Cbp_ClosureCheck
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:40:56.284514+00:00
-- url     : https://prove2.me/theorems/b354bae0-d1b5-4ab0-92d7-fc58bf235929
-- title:
--   Tile.Construction.Passes.Cbp.ClosureCheck
-- statement:
--   # Closure of a state mask -/.
--
--   Definition layer of module `Tile.Construction.Passes.Cbp.ClosureCheck` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/ClosureCheck.lean

import Definitions.hex_6c.hex_89.Def_Tile_Construction_Platform_StaticContracts

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.ClosureCheck

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

/-- Every option of every row of a marked state targets a marked state. Row
`i` belongs to state `i / 2`. -/
def closedFrom (mask : Nat) : Nat → List (List (Bool × Nat)) → Bool
  | _, [] => true
  | i, row :: rows =>
      (!mask.testBit (i / 2) || row.all fun option => mask.testBit option.2) &&
        closedFrom mask (i + 1) rows

def closed6From (mask : Nat) : Nat → List (List (Bool × Nat)) → Bool
  | _, [] => true
  | i, row :: rows =>
      (List.range 6).all (fun k => !mask.testBit (6 * (i / 2) + k) ||
        row.all fun option => mask.testBit (6 * option.2 + (k + 1) % 6)) &&
        closed6From mask (i + 1) rows

/-- Targets of a state on both read bits, through the balanced view. -/
def targets (D : Data) (state : Nat) : List Nat :=
  let record := Tile.Construction.Select.TraceTable.recAt
      (Tile.Construction.Select.TraceTable.recTree D) state
  record.2.1.map Prod.snd ++ record.2.2.map Prod.snd

/-- Worklist search from marked seeds; `next` lists the successors of a bit. -/
def search (next : Nat → List Nat) : Nat → List Nat → Nat → Nat
  | 0, _, mask => mask
  | _, [], mask => mask
  | fuel + 1, bit :: todo, mask =>
      let fresh := (next bit).filter fun b => !mask.testBit b
      search next fuel (fresh ++ todo) (fresh.foldl (fun m b => m ||| 2 ^ b) mask)

def stateMask (D : Data) (start : Nat) : Nat :=
  search (targets D) 20000 [start] (2 ^ start)

/-- Successor bits of a state/residue bit: the targets' bits at the next residue. -/
def residueNext (D : Data) (bit : Nat) : List Nat :=
  (targets D (bit / 6)).map fun t => 6 * t + (bit % 6 + 1) % 6

def residueMask (D : Data) : Nat :=
  search (residueNext D) 40000 [6 * 3] (2 ^ (6 * 3))

def takeFreeCheck (D : Data) (start : Nat) : Bool :=
  let mask := stateMask D start
  closedFrom mask 0 D.optTable && mask.testBit start &&
    !mask.testBit 4 && !mask.testBit 5 && !mask.testBit 745 && !mask.testBit 1513

/-- E-layer closure: bit `7 * state + j` marks a state after the first `j`
bits of E. Every option of a marked row whose read bit is E's bit `j` must
reach a marked state at layer `j + 1`. Row `i` reads `i % 2 = 1`. -/
def closedEFrom (mask : Nat) : Nat → List (List (Bool × Nat)) → Bool
  | _, [] => true
  | i, row :: rows =>
      (List.range 6).all (fun j =>
        !(InstalledCbp.endBits.getD j false == decide (i % 2 = 1)) ||
          !mask.testBit (7 * (i / 2) + j) ||
          row.all fun option => mask.testBit (7 * option.2 + (j + 1))) &&
        closedEFrom mask (i + 1) rows

/-- Successor bits of an E-layer bit: the options on E's bit `j` lead to layer `j + 1`. -/
def layerNext (D : Data) (bit : Nat) : List Nat :=
  if bit % 7 < 6 then
    let record := Tile.Construction.Select.TraceTable.recAt
        (Tile.Construction.Select.TraceTable.recTree D) (bit / 7)
    ((if InstalledCbp.endBits.getD (bit % 7) false then record.2.2 else record.2.1).map
      fun option => 7 * option.2 + (bit % 7 + 1))
  else []

/-- The layer-`0` bits of the residue-one states. -/
def layerSeeds (residue : Nat) : List Nat :=
  ((List.range 2904).filter fun s => residue.testBit (6 * s + 1)).map (7 * ·)

/-- The E-layer search seeded by the residue-one states. -/
def layerMask (D : Data) (residue : Nat) : Nat :=
  search (layerNext D) 40000 (layerSeeds residue)
    ((layerSeeds residue).foldl (fun m b => m ||| 2 ^ b) 0)

def absorbedCheck (D : Data) : Bool :=
  let residue := residueMask D
  let layer := layerMask D residue
  closed6From residue 0 D.optTable && residue.testBit (6 * 3) &&
    decide (residue < 2 ^ (6 * 2904)) && closedEFrom layer 0 D.optTable &&
    decide (layer < 2 ^ (7 * 2904)) &&
    (List.range 2904).all fun state =>
      (!residue.testBit (6 * state + 1) || layer.testBit (7 * state)) &&
        (!layer.testBit (7 * state + 6) || (state == 2370 || state == 2563 || state == 2852))

end Tile.Construction.Passes.Cbp.ClosureCheck



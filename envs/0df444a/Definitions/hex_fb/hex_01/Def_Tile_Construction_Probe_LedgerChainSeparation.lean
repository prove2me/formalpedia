-- Prove2me | Definitions.hex_fb.hex_01.Def_Tile_Construction_Probe_LedgerChainSeparation
-- name    : Tile_Construction_Probe_LedgerChainSeparation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:30:56.122043+00:00
-- url     : https://prove2.me/theorems/fb01d4de-b425-5da6-9a97-dcfc0e37b736
-- title:
--   Tile.Construction.Probe.LedgerChainSeparation
-- statement:
--   The initial chain is disjoint from future probe/reset vacancies.
--
--   Definition layer of module `Tile.Construction.Probe.LedgerChainSeparation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/LedgerChainSeparation.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_79.hex_f7.Def_Tile_Construction_Probe_RowFrame
import Definitions.hex_ba.hex_d0.Def_Tile_Construction_Passes_Declared
import Definitions.hex_9c.hex_c0.Def_Tile_Construction_Chain_Chain
import Definitions.hex_99.hex_2a.Def_Tile_Construction_Probe_SpellFaithful3_grp

set_option autoImplicit false

namespace Tile.Construction.Probe.LedgerChainSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.ResetBoxes (tailBoxes colBoxes headBoxes)

open Tile.Construction.Probe.Word

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox)

/-- Put a local probe/reset cell in generation `k`, leaving its column free. -/
def frameCell (k : ℕ) (c : Cell) : Cell :=
  (c.1, c.2.1 + 17 * ((k : ℤ) + 1), c.2.2 - 14)

/-- Permitted relative columns for chain writes versus probe routes.
The exit X is not a chain write and is explicitly excluded. -/
def probeColumns : CKind → ℤ → Bool
  | .TC, d => decide (d ≠ 1)
  | .HS, d => decide (d ≠ -1)
  | .X, _ => false
  | _, _ => true

/-- The only chain/reset contact is W against the tail at the same column. -/
def resetColumns (k : CKind) (r : ℕ) (d : ℤ) : Bool :=
  if k = .X then false else if k = .W ∧ r = 0 then decide (d ≠ 0) else true

/-- The boxes of a chain piece: its corner segments. -/
def chainBoxes (k : CKind) : List Box := cornerBoxes (chainTurns k)

/-- The boxes of the reset classes: tail, first column, middle column, head, exit. -/
def resetClassBoxes : ℕ → List Box
  | 0 => tailBoxes
  | 1 => colBoxes true
  | 2 => colBoxes false
  | 3 => headBoxes
  | 4 => [segBox (-1, 18, 1) (-1, 18, 1)]
  | _ => []

/-- The actual pieces written by the chain, excluding its unplaced handoff. -/
def writePieces (n m : ℕ) : List (CKind × ℤ) :=
  (.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
    (mtail n ++ (qtail 2 n ++ wtail n m))

/-- The only row-zero carried cells not supplied by the chain are the input
read guards. The initial ledger must reserve these exact occupied cells. -/
def initialReadCells (n m : ℕ) (ds : List Bool) : Finset (Position 3) :=
  listUnion ((rowDriver n m ds 0).stations pInitial (true :: probeTail ds 0))
    (fun t => {Position.translate (rowOffset n m ds 0)
      (Position.translate ((probeDriver .even).origin t.2.2.length) (readGuard t.2.1))})

end Tile.Construction.Probe.LedgerChainSeparation



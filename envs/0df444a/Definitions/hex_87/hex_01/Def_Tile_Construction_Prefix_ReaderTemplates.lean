-- Prove2me | Definitions.hex_87.hex_01.Def_Tile_Construction_Prefix_ReaderTemplates
-- name    : Tile_Construction_Prefix_ReaderTemplates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:15:45.622212+00:00
-- url     : https://prove2.me/theorems/8701e324-d00d-42d4-8e01-e225d7af4ef5
-- title:
--   Tile.Construction.Prefix.ReaderTemplates
-- statement:
--   Zero-origin station templates of the Q6SER pass (odd parity), by rule.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderTemplates` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderTemplates.lean

import Definitions.hex_48.hex_82.Def_Tile_Construction_Prefix_ReaderTemplatesCore
import Definitions.hex_90.hex_b0.Def_Tile_Construction_Prefix_StockTemplate

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

noncomputable section

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.SemanticGeometry (suffix)

/-- The LU row entered in a state: the LU row of its typed source state. -/
def qLu (s : QState) : Nat := Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 0)

/-- One occurrence: the rows of the station rule at the typed source state, numbered by the stock's
rule numbering, and the geometry from `qkindOf`. -/
def reader (s : QState) (b : Bool) : QReader b where
  entry := ⟨Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 4)⟩
  guard := ⟨Tile.Construction.Prefix.Stock.q6Idx (.branch (sourceState s) b 0)⟩
  lu := qLu s
  ln := Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 1)
  pb := Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 2)
  bl := Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 3)
  tail := (Tile.Construction.Prefix.StockTemplate.tailRows (sourceState s) b).map Tile.Construction.Prefix.Stock.q6Idx
  geometry := qkindOf s b

def qgeoOf (s : QState) (b : Bool) : Nat := (reader s b).geometry.ordinal

/-- Ordered station indices: the station rule's rows at the typed source state. -/
def qidx (s : QState) (b : Bool) : List Nat := (reader s b).indices

/-- The numeric station template. -/
def qtemplate (s : QState) (b : Bool) : List (Position 3 × Nat) :=
  (qgeom (qgeoOf s b)).zip (qidx s b)

/-- The written bit is deposited: the station occupies the working-row cell of
its output bit and not the other one; a tail station also occupies the probe-row
cell of its output bit and not the other one. -/
def qwriteOK (s : QState) (b : Bool) : Bool :=
  let g := qgeom (qgeoOf s b)
  let c := (qdelta s b).1
  decide (nextReadGuard c ∈ g) && decide (nextReadGuard (!c) ∉ g) &&
  (decide (qcls s b ≠ 1) || (decide (probeStore c ∈ g) && decide (probeStore (!c) ∉ g)))

end

end Tile.Construction.Prefix.Q6serGen



-- Prove2me | Definitions.hex_9e.hex_2d.Def_Tile_Construction_Passes_Delay_Reader
-- name    : Tile_Construction_Passes_Delay_Reader
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:52:03.657676+00:00
-- url     : https://prove2.me/theorems/9e2d4540-02cb-4cae-b3f5-e43b54d33136
-- title:
--   Tile.Construction.Passes.Delay.Reader
-- statement:
--   The eight physical reader roles of a DELAY station.  The unchanged R1.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.Reader` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Reader.lean

import Definitions.hex_1c.hex_27.Def_Tile_Construction_Passes_Lift_Lft1Store_grp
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Reader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

set_option backward.isDefEq.respectTransparency false in
inductive Role where
  | lu | ln | pb | bl | en | branch | branchBack | branchLow
  deriving DecidableEq, Fintype

def branchY (b : Bool) : Int := if b then 2 else 0

def readerPos (b : Bool) : Role → Position 3
  | .lu => pos (-1) 1 1
  | .ln => pos 0 1 1
  | .pb => pos 1 1 1
  | .bl => pos 1 1 0
  | .en => pos 2 1 0
  | .branch => pos 2 (branchY b) 0
  | .branchBack => pos 1 (branchY b) 0
  | .branchLow => pos 1 (if b then 3 else -1) 0

def readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Role → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label
  | .lu => fun e =>
      if e = zm then some (.north μ (.lo p s 3))
      else if e = xp then some (.north μ (.ln p s 0)) else none
  | .ln => fun e =>
      if e = xm then some (.north μ (.ln p s 0))
      else if e = xp then some (.north μ (.ln p s 1)) else none
  | .pb => fun e =>
      if e = xm then some (.north μ (.ln p s 1))
      else if e = zm then some (.north μ (.bi p s)) else none
  | .bl => fun e =>
      if e = zp then some (.north μ (.bi p s))
      else if e = xp then some (.north μ (.cp p s)) else none
  | .en => fun e =>
      if e = xm then some (.north μ (.cp p s))
      else if e = ym then some (.north μ (.branch p s false))
      else if e = yp then some (.north μ (.branch p s true)) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (.north μ (.branch p s b))
      else if e = xm then some (.north μ (.q p s b)) else none
  | .branchBack => fun e =>
      if e = xp then some (.north μ (.q p s b))
      else if e = (if b then yp else ym) then some (.north μ (.d p s b)) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (.north μ (.d p s b))
      else if e = xm then some (.north μ (.sa p s b)) else none

def readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTile μ p s b role)

end Tile.Construction.Passes.Delay.Reader



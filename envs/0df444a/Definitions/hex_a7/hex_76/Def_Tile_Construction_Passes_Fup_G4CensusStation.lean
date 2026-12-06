-- Prove2me | Definitions.hex_a7.hex_76.Def_Tile_Construction_Passes_Fup_G4CensusStation
-- name    : Tile_Construction_Passes_Fup_G4CensusStation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:46:21.553609+00:00
-- url     : https://prove2.me/theorems/a7768402-31ef-424e-8629-ede7177905f8
-- title:
--   Tile.Construction.Passes.Fup.G4CensusStation
-- statement:
--   G4 census, all LIFT_1 station families at once.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.G4CensusStation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4CensusStation.lean

import Definitions.hex_ce.hex_34.Def_Tile_Construction_Passes_Delay_DepositCatalogSources_grp
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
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
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Fup.G4CensusReturn

/-- All labels on the faces of some tiles (with repetition). -/
def labsOf (ts : List (PhysicalTile 3 LL)) : List LL := ts.flatMap fun t => (faces6 t).filterMap id

def readerLabs (b : Bool) : List LL :=
  [.lo false 3, .ln 0, .ln 1, .bi, .cp, .branch false, .branch true, .q b, .d b, .sa b]

/-- Last `northPath` index and the shear index of the north run. -/
def northTop (b : Bool) : ℕ := if b then 11 else 17

def northShear (b : Bool) : ℕ := if b then 9 else 13

def storeLabs (p : Parity) (b : Bool) : List LL :=
  [.store .saSb, .store .sbSc] ++ (if p = .odd then [.store .saSa2] else []) ++
    ((List.range (northTop b + 1)).filter (fun n => n != northShear b)).map
        (fun n => LL.northPath n) ++
    (if p = .odd then (List.range 5).map (fun n => LL.oddRepair n)
      else [.evenJog 0, .evenJog 1, .evenDrop 0, .evenDrop 1]) ++
    [.returnPath 0, .bridge 0 false, .bridge 0 true]

/-- Return edges and the two holes (G4-a), per shape. -/
def returnCount (p : Parity) (b : Bool) : ℕ :=
  if p = .odd then (if b then 31 else 29) else (if b then 27 else 25)

def returnBridgeHole (p : Parity) (b : Bool) : ℕ :=
  if p = .odd then (if b then 12 else 8) else (if b then 8 else 4)

def returnShearHole (p : Parity) (b : Bool) : ℕ :=
  if p = .odd then (if b then 15 else 13) else (if b then 11 else 9)

def returnLabs (p : Parity) (b : Bool) : List LL :=
  ((List.range (returnCount p b)).filter
      (fun n => n != returnBridgeHole p b && n != returnShearHole p b)).map
          (fun n => LL.returnPath n) ++
    [.bridge 1 false, .bridge 1 true, .lo true 0]

def loLabs (p : Parity) : List LL :=
  (if p = .odd then [.lo true 0] else [.lo true 0, .lo true 1, .lo true 2]) ++ [.guide .entrance]

def guideLabs : List LL :=
  [.guide .entrance, .guide .fork] ++ (List.finRange 62).map fun i => .guide (.edge i)

def forkLabs : List LL := [.guide .fork, .lo true 3, .reset]

/-- **The non-shear labels of the station of shape `(p, b)`.** -/
def stationLabs (p : Parity) (b : Bool) : List LL :=
  readerLabs b ++ storeLabs p b ++ returnLabs p b ++ loLabs p ++ guideLabs ++ forkLabs

deriving instance Repr for LL

end Tile.Construction.Passes.Fup.G4CensusStation



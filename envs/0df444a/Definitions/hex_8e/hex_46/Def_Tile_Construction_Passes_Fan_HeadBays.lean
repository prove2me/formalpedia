-- Prove2me | Definitions.hex_8e.hex_46.Def_Tile_Construction_Passes_Fan_HeadBays
-- name    : Tile_Construction_Passes_Fan_HeadBays
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:22:37.8268+00:00
-- url     : https://prove2.me/theorems/8e464c2a-7ff6-4db7-819b-7f24dbb71bbc
-- title:
--   Tile.Construction.Passes.Fan.HeadBays
-- statement:
--   Source-indexed boundary facts for all three FAN head bays. -/.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.HeadBays` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/HeadBays.lean

import Definitions.hex_b3.hex_39.Def_Tile_Construction_Passes_Tdn_Route_grp
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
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
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadBays

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- The three source indices at which the head exposes a gate. -/
def bayForkNat (k : Bay) : Nat :=
  if k = 0 then 49 else if k = 1 then 92 else 135

/-- The head polyline has 136 cells (one closed fact, checked once by the kernel; consumers
rewrite with it instead of letting `decide` unfold the polyline). -/
theorem headPoints_length : (headPoints (-1)).length = 136 := by decide +kernel

theorem bayForkNat_lt (k : Bay) : bayForkNat k < (headPoints (-1)).length := by
  rw [headPoints_length]; unfold bayForkNat; split_ifs <;> omega

def bayForkIndex (k : Bay) : Fin (headPoints (-1)).length :=
  ⟨bayForkNat k, bayForkNat_lt k⟩

/-- Only bays zero and one have a continuing head cell. -/
def continuingBay (k : Fin 2) : Bay := ⟨k.val, by omega⟩

theorem continuing_next_lt (k : Fin 2) :
    (bayForkIndex (continuingBay k)).val + 1 < (headPoints (-1)).length := by
  show bayForkNat (continuingBay k) + 1 < (headPoints (-1)).length
  rw [headPoints_length]
  unfold bayForkNat continuingBay
  fin_cases k <;> first | decide | simp

def bayNextIndex (k : Fin 2) : Fin (headPoints (-1)).length :=
  ⟨(bayForkIndex (continuingBay k)).val + 1, continuing_next_lt k⟩

end Tile.Construction.Passes.Fan.HeadBays



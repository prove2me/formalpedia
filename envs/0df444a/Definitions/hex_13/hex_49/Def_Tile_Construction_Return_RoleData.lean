-- Prove2me | Definitions.hex_13.hex_49.Def_Tile_Construction_Return_RoleData
-- name    : Tile_Construction_Return_RoleData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:21:08.044321+00:00
-- url     : https://prove2.me/theorems/13491267-6f44-41f7-b7ec-3cbf066714fe
-- title:
--   Tile.Construction.Return.RoleData
-- statement:
--   The public RET spellings now arise from the body grammar.
--
--   Definition layer of module `Tile.Construction.Return.RoleData` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RoleData.lean

import Definitions.hex_25.hex_62.Def_Tile_Construction_Return_BodyGrammar_grp
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Construction.Return.RoleData

open Tile.Construction.Return.Source

def centreIndex : Fin 290 := ⟨1, by omega⟩

def decodeNonCentre (i : Fin 290) : NonCentreLabel :=
  if i.val < 2 then .prbClimb
  else if i.val < 289 then .retWire (Tile.Construction.Return.BodyGrammar.bodyAt i.val).spell
  else .seedLink

def decode (i : Fin 290) : SourceLabel :=
  Tile.Construction.Return.Source.decodeWith centreIndex decodeNonCentre i

def labelName (i : Fin 290) : String := (decode i).spell

/-- Consecutive repaired row indices, all beyond the RET_START row. -/
structure RepairSpan where
  first : Nat
  count : Nat
  first_ge : 2 ≤ first
  in_stock : first + count ≤ 305

def RepairSpan.rows (r : RepairSpan) : List (Fin 305) :=
  List.ofFn fun j : Fin r.count =>
    ⟨r.first + j.val, by have := j.isLt; have := r.in_stock; omega⟩

def emitRepair (rs : List RepairSpan) : List (Fin 305) :=
  rs.flatMap RepairSpan.rows

def walkSpans : List RepairSpan :=
  [⟨2, 49, by omega, by omega⟩,
   ⟨61, 1, by omega, by omega⟩,
   ⟨63, 3, by omega, by omega⟩,
   ⟨68, 1, by omega, by omega⟩,
   ⟨73, 29, by omega, by omega⟩,
   ⟨140, 2, by omega, by omega⟩,
   ⟨148, 10, by omega, by omega⟩,
   ⟨162, 2, by omega, by omega⟩,
   ⟨168, 44, by omega, by omega⟩,
   ⟨295, 1, by omega, by omega⟩,
   ⟨297, 3, by omega, by omega⟩]

def cSpans : List RepairSpan :=
  [⟨66, 2, by omega, by omega⟩,
   ⟨102, 6, by omega, by omega⟩,
   ⟨158, 2, by omega, by omega⟩,
   ⟨164, 1, by omega, by omega⟩,
   ⟨212, 2, by omega, by omega⟩]

def dSpans : List RepairSpan :=
  [⟨108, 1, by omega, by omega⟩,
   ⟨142, 2, by omega, by omega⟩,
   ⟨160, 2, by omega, by omega⟩,
   ⟨214, 32, by omega, by omega⟩]

def walk11Continuation : List (Fin 305) := emitRepair walkSpans

def realC : List (Fin 305) := emitRepair cSpans

def realD : List (Fin 305) := emitRepair dSpans

/-- The synthetic C/D rows removed from the native stock: the repaired `C` rows and `D` rows. -/
def syntheticCD : List (Fin 305) := realC ++ realD

def ain0 : Fin 305 := ⟨199, by omega⟩

end Tile.Construction.Return.RoleData



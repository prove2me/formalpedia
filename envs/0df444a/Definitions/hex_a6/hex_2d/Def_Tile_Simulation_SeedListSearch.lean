-- Prove2me | Definitions.hex_a6.hex_2d.Def_Tile_Simulation_SeedListSearch
-- name    : Tile_Simulation_SeedListSearch
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:27:58.514902+00:00
-- url     : https://prove2.me/theorems/a62dd844-738b-4a2f-8bee-59961c76829d
-- title:
--   Tile.Simulation.SeedListSearch
-- statement:
--   Least growth histories inside a finite envelope.
--
--   Definition layer of module `Tile.Simulation.SeedListSearch` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/SeedListSearch.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_5a.hex_0e.Def_Tile_Simulation_SeedListReplay
import Definitions.hex_fc.hex_22.Def_Tile_Simulation_BoundedLengthSearch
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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

namespace SeedListSearch

open SeedListReplay BoundedLengthSearch

universe v

noncomputable section

/-- Entry `j` of the history numbered `idx`. -/
def histAt (E : List (List ℤ)) (N idx j : ℕ) : SeedPlacementCode :=
  ⟨E.getD (seqAt (E.length * N) idx j / N) [], seqAt (E.length * N) idx j % N⟩

/-- The history of length `len` numbered `idx`. -/
def hist (E : List (List ℤ)) (N idx len : ℕ) : List SeedPlacementCode :=
  (List.range len).map (histAt E N idx)

variable {d : ℕ} {Label : Type v} [DecidableEq Label] {platform : TilePlatform d Label}

/-- The search predicate: a valid history from `L` whose result is accepted. -/
def searchValid (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (E : List (List ℤ)) (accept : List SeedPlacementCode → Bool) (len idx : ℕ) : Bool :=
  valid index L (hist E index.tileCount idx len) &&
    accept (L ++ hist E index.tileCount idx len)

/-- **The grown list.** -/
def grow (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (E : List (List ℤ)) (accept : List SeedPlacementCode → Bool) (Lmax : ℕ) :
    List SeedPlacementCode :=
  Option.casesOn (leastLength (E.length * index.tileCount) Lmax (searchValid index L E accept))
    L fun r => L ++ hist E index.tileCount r.2 r.1

end

end SeedListSearch

end Simulation

end Tile



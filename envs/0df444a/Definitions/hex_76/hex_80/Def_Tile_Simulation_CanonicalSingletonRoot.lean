-- Prove2me | Definitions.hex_76.hex_80.Def_Tile_Simulation_CanonicalSingletonRoot
-- name    : Tile_Simulation_CanonicalSingletonRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:18:29.594516+00:00
-- url     : https://prove2.me/theorems/7680efd9-bae9-4fa6-ae3f-3d2107cbbc49
-- title:
--   Tile.Simulation.CanonicalSingletonRoot
-- statement:
--   A singleton root computed from the supplied canonical seed syntax.
--
--   Definition layer of module `Tile.Simulation.CanonicalSingletonRoot` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/CanonicalSingletonRoot.lean

import Definitions.hex_2f.hex_cb.Def_Tile_Simulation_CanonicalTarget
import Init.Core
import Init.Data.List.Basic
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
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.List.Sort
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

namespace Tile.Simulation.CanonicalSingletonRoot

open Tile.ATAM

attribute [local irreducible] CanonicalTargetCode.tileFinset
  CanonicalTargetCode.decodeSeed

/-- The first supplied seed entry, with an explicit total fallback. -/
def rootEntry (code : CanonicalTargetCode 2) : PositionCode × ℕ :=
  code.seed.headD (⟨[0, 0]⟩, 0)

/-- Change only the seed syntax, retaining its first supplied entry. -/
def rootCode (code : CanonicalTargetCode 2) : CanonicalTargetCode 2 :=
  { code with seed := [code.seed.headD (⟨[0, 0]⟩, 0)] }

end Tile.Simulation.CanonicalSingletonRoot



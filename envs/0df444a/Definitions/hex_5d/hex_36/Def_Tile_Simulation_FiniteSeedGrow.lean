-- Prove2me | Definitions.hex_5d.hex_36.Def_Tile_Simulation_FiniteSeedGrow
-- name    : Tile_Simulation_FiniteSeedGrow
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:20:09.367781+00:00
-- url     : https://prove2.me/theorems/5d362e20-17a9-4442-95fb-6b6fdb55d62a
-- title:
--   Tile.Simulation.FiniteSeedGrow
-- statement:
--   Finite target seeds by a least growth search.
--
--   Definition layer of module `Tile.Simulation.FiniteSeedGrow` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/FiniteSeedGrow.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_81.hex_95.Def_Tile_Simulation_ProgramData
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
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

namespace FiniteSeedGrow

open ATAM Geometry

universe u v

noncomputable section

/-- The cells of an envelope, as positions. -/
def envFinset (d : ℕ) (E : List (List ℤ)) : Finset (Position d) :=
  (E.map fun l => (⟨l, 0⟩ : SeedPlacementCode).position d).toFinset

variable {d t : ℕ} {Label : Type v} [DecidableEq Label] {TL : Type u} [DecidableEq TL]
  {platform : TilePlatform d Label}

variable {scale : ℕ+}
  {R : Blocks.Representation d t scale (TileType d (GluePort Label)) (TileType t (GluePort TL))}
  {slice : Blocks.SliceEmbedding t d}
  {Sim : System d Label} {T : System t TL}

section Main

end Main

end

end FiniteSeedGrow

end Simulation

end Tile



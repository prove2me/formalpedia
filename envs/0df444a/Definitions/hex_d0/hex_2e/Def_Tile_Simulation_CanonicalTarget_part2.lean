-- Prove2me | Definitions.hex_d0.hex_2e.Def_Tile_Simulation_CanonicalTarget_part2
-- name    : Tile_Simulation_CanonicalTarget_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:11:06.134059+00:00
-- url     : https://prove2.me/theorems/d02e5cfb-f4e7-482c-a70a-fc6a05b2d553
-- title:
--   Tile.Simulation.CanonicalTarget (part 2)
-- statement:
--   Canonical first-order target codes.
--
--   Part 2 of the definition layer of module `Tile.Simulation.CanonicalTarget` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/CanonicalTarget.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_cb.Def_Tile_Simulation_CanonicalTarget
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

namespace Tile

namespace Simulation

open ATAM

theorem directionSignBit_lt_two (s : Geometry.AxisSign) :
    directionSignBit s < 2 := by
  cases s <;> simp [directionSignBit]

/-- The serialization bit remembers the sign. -/
theorem directionSignBit_injective : Function.Injective directionSignBit := by
  intro s t h
  cases s <;> cases t <;>
    first
      | rfl
      | simp [directionSignBit] at h

/-- Every canonical face index lies below the required face-list arity
`2 * d`. -/
theorem directionIndex_lt {d : ℕ} (e : Geometry.Direction d) :
    directionIndex e < 2 * d := by
  have haxis := e.axis.isLt
  have hsign := directionSignBit_lt_two e.sign
  unfold directionIndex
  omega

/-- The canonical face order separates distinct faces, so a positional face
list carries no hidden identification of directions.  Injectivity follows
from Euclidean division of the serial index by two. -/
theorem directionIndex_injective {d : ℕ} :
    Function.Injective (directionIndex (d := d)) := by
  intro e f h
  unfold directionIndex at h
  have hesign := directionSignBit_lt_two e.sign
  have hfsign := directionSignBit_lt_two f.sign
  have haxis : e.axis = f.axis := by
    apply Fin.ext
    omega
  have haxisval : (e.axis : ℕ) = (f.axis : ℕ) := congrArg Fin.val haxis
  have hbit : directionSignBit e.sign = directionSignBit f.sign := by omega
  exact Geometry.Direction.ext haxis (directionSignBit_injective hbit)

namespace PositionCode

end PositionCode

namespace TileCode

end TileCode

namespace CanonicalTargetCode

variable {d : ℕ}

end CanonicalTargetCode

end Simulation

end Tile



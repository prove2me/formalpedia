-- Prove2me | Definitions.hex_07.hex_19.Def_Tile_Simulation_IntrinsicUniversality_part2
-- name    : Tile_Simulation_IntrinsicUniversality_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:16:40.064627+00:00
-- url     : https://prove2.me/theorems/0719e087-512c-4277-b286-8f2ceb2419f6
-- title:
--   Tile.Simulation.IntrinsicUniversality (part 2)
-- statement:
--   The pointwise core of intrinsic universality.
--
--   Part 2 of the definition layer of module `Tile.Simulation.IntrinsicUniversality` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/IntrinsicUniversality.lean

import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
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

universe u v

namespace PackedSystem

end PackedSystem

namespace TilePlatform

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

end TilePlatform

/-- The strongest repaired target class for the positive theorem, with seed
finiteness written explicitly at the interface.  The second conjunct follows
from `System.seed_finite`; retaining it here records that the theorem covers
the full finite-seed aTAM domain rather than only singleton seeds. -/
def FiniteSeedTemperatureOneATAM {d : ℕ}
    (target : PackedSystem.{u} d) : Prop :=
  target.system.TemperatureOne ∧ target.system.seed.support.Finite

/-- The source-faithful Section 4 target class: temperature one and exactly
one occupied seed location.  It is deliberately separate from the strongest
finite-seed repair, whose additional seed-lift proof cannot be obtained by
changing this definition. -/
def SingletonSeedTemperatureOneATAM {d : ℕ}
    (target : PackedSystem.{u} d) : Prop :=
  target.system.TemperatureOne ∧
    ∃ p : Geometry.Position d, target.system.seed.support = {p}

end Simulation

end Tile



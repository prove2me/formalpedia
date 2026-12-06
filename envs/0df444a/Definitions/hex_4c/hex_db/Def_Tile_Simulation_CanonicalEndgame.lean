-- Prove2me | Definitions.hex_4c.hex_db.Def_Tile_Simulation_CanonicalEndgame
-- name    : Tile_Simulation_CanonicalEndgame
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:35:49.298259+00:00
-- url     : https://prove2.me/theorems/4cdbe7db-a58d-4646-b0a4-1f45aa05bad8
-- title:
--   Tile.Simulation.CanonicalEndgame
-- statement:
--   The semantic positive theorem reduced to canonical codes.
--
--   Definition layer of module `Tile.Simulation.CanonicalEndgame` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/CanonicalEndgame.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_81.hex_95.Def_Tile_Simulation_ProgramData
import Definitions.hex_d1.hex_c3.Def_Tile_Simulation_FiniteSeedLift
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

namespace Tile

namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  (platform : TilePlatform simulatorDim SimulatorLabel)
  (slice : Blocks.SliceEmbedding targetDim simulatorDim)

/-- The admissible canonical codes of the endgame: temperature one and one
seed entry. -/
def EndgameAdmissible (code : CanonicalTargetCode targetDim) : Prop :=
  code.temperature = 1 ∧ code.seed.length = 1

/-- **The remaining semantic obligation.**  Every admissible valid canonical
code has a canonical pointwise simulation of its decoded target on the fixed
platform at temperature one, with an inventory-legal representation. -/
def CanonicalCodeCertified : Prop :=
  ∀ (code : CanonicalTargetCode targetDim) (hcode : code.Valid),
    EndgameAdmissible code →
      ∃ cp : CanonicalPointwiseSimulation platform 1 slice (code.packed hcode),
        cp.pointwise.representation.RangeIn (code.system hcode).tileSet

end Simulation

end Tile



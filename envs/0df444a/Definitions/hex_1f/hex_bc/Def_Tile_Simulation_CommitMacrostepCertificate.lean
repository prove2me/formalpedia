-- Prove2me | Definitions.hex_1f.hex_bc.Def_Tile_Simulation_CommitMacrostepCertificate
-- name    : Tile_Simulation_CommitMacrostepCertificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:19:48.877813+00:00
-- url     : https://prove2.me/theorems/1fbcd014-8d42-4c33-bd09-3212f4aea277
-- title:
--   Tile.Simulation.CommitMacrostepCertificate
-- statement:
--   The macrostep certificate: canonical fibers from local physical facts.
--
--   Definition layer of module `Tile.Simulation.CommitMacrostepCertificate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/CommitMacrostepCertificate.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d9.hex_ed.Def_Tile_Assembly_Omega
import Definitions.hex_af.hex_6c.Def_Tile_ATAM_TileType
import Batteries.Data.Fin.Lemmas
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
import Mathlib.Data.List.Infix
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

namespace CommitMacrostepCertificate

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  [DecidableEq (TileType simulatorDim (GluePort SimulatorLabel))]

/-- Limits of immutable chains depend only on the stage configurations. -/
theorem omegaChain_limit_congr {location payload : Type*}
    {chain chain' : Configuration.OmegaChain location payload}
    (h : chain.state = chain'.state) : chain.limit = chain'.limit := by
  cases chain
  cases chain'
  cases h
  rfl

namespace MacrostepData

end MacrostepData

end CommitMacrostepCertificate

end Simulation

end Tile



-- Prove2me | Definitions.hex_16.hex_0c.Def_Tile_Simulation_FrontierLiveness
-- name    : Tile_Simulation_FrontierLiveness
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:50:46.254216+00:00
-- url     : https://prove2.me/theorems/160c8dfe-1785-4eae-bb8d-a4b54a1ff7b0
-- title:
--   Tile.Simulation.FrontierLiveness
-- statement:
--   Terminal soundness is a liveness statement.
--
--   Definition layer of module `Tile.Simulation.FrontierLiveness` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/FrontierLiveness.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6b.hex_96.Def_Tile_ATAM_Terminal_part2
import Definitions.hex_1b.hex_01.Def_Tile_Simulation_Productions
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

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- **An open target frontier keeps the simulator alive.**

Whenever a producible simulator state decodes to a target state that still
admits a legal attachment, the simulator itself still admits one -- anywhere,
by any tile.  The target attachment already carries vacancy at its own cell, so
no separate "still undecoded" hypothesis is needed. -/
def OpenFrontierIsLive
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ (source : simulator.State), simulator.Producible source →
    ∀ (alpha : target.State), target.Producible alpha →
      alpha.1 = R.represented slice source.1 →
      ∀ (y : Geometry.Position targetDim)
        (t : TileType targetDim (GluePort TargetLabel)),
        target.CanAttach alpha y t →
          ∃ (cell : Geometry.Position simulatorDim)
            (tile : TileType simulatorDim (GluePort SimulatorLabel)),
            simulator.CanAttach source cell tile

/-- **Terminal soundness from liveness.**  The only other input is image
soundness, which the certificate already carries. -/
theorem terminal_sound_of_openFrontier
    (himage : ∀ source : simulator.State, simulator.Producible source →
      target.RawProducible (R.represented slice source.1))
    (hlive : OpenFrontierIsLive R slice simulator target)
    (source : simulator.State) (hsource : simulator.Producible source)
    (hterminal : simulator.Terminal source) :
    target.RawTerminal (R.represented slice source.1) := by
  obtain ⟨alpha, halpha, hdecode⟩ := himage source hsource
  refine ⟨alpha, halpha, ?_, hdecode⟩
  rw [System.terminal_iff_no_canAttach]
  intro y t hattach
  obtain ⟨cell, tile, hsim⟩ := hlive source hsource alpha halpha hdecode y t hattach
  exact (System.terminal_iff_no_canAttach simulator source).mp hterminal cell tile hsim

namespace FrontierOwnership

variable {Owner : Type*}

end FrontierOwnership

end Simulation

end Tile

namespace Tile.Simulation

end Tile.Simulation



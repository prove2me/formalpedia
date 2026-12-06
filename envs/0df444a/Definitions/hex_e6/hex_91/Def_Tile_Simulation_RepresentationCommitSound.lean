-- Prove2me | Definitions.hex_e6.hex_91.Def_Tile_Simulation_RepresentationCommitSound
-- name    : Tile_Simulation_RepresentationCommitSound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:13:19.001329+00:00
-- url     : https://prove2.me/theorems/e691cce3-e112-4e1c-aac9-e8e477b5b42a
-- title:
--   Tile.Simulation.RepresentationCommitSound
-- statement:
--   Paper one-step commit soundness for an arbitrary block representation.
--
--   Definition layer of module `Tile.Simulation.RepresentationCommitSound` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/RepresentationCommitSound.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_3e.hex_d7.Def_Tile_Blocks_BlockLocality
import Definitions.hex_cd.hex_89.Def_Tile_Simulation_PaperSimulation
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

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace RepresentationCommitSound

open ATAM Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  (R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel)))
  (slice : Blocks.SliceEmbedding targetDim simulatorDim)
  (simulator : System simulatorDim SimulatorLabel)
  (target : System targetDim TargetLabel)

/-- **The physical obligation.**  A placement that resolves block `x` from
undecoded to the target tile `t` names a tile attachable at `x` in every
producible target state whose contents are the before-image. -/
def CommitAttachable : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.OneStepEvent before after →
    simulator.Producible before →
    ∀ (x : Geometry.Position targetDim)
      (t : TileType targetDim (GluePort TargetLabel)),
      R.represented slice before.1 x = none →
      R.represented slice after.1 x = some t →
      ∀ alpha : target.State, target.Producible alpha →
        alpha.1 = R.represented slice before.1 →
          target.CanAttach alpha x t

/-- The placed assembly of a one-step event. -/
theorem event_after_val {before after : simulator.State}
    (event : simulator.OneStepEvent before after) :
    after.1 = before.1.place event.position event.tile := by
  obtain ⟨p, t, hc, rfl⟩ := event
  exact System.attachState_val simulator before p t hc

/-- A one-step event extends the assembly. -/
theorem event_isSubconfiguration {before after : simulator.State}
    (event : simulator.OneStepEvent before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  have hafter := event_after_val simulator event
  have hvac : before.1 event.position = none := event.canAttach.2.1
  intro q a hq
  rw [hafter]
  by_cases hqp : q = event.position
  · subst hqp
    rw [hvac] at hq
    cases hq
  · rw [Configuration.place_of_ne _ _ hqp]
    exact hq

/-- **Paper one-step commit soundness of an arbitrary block representation**
from the commit obligation.  The neutral branches use only block locality and
representation monotonicity. -/
theorem paperOneStepCommitSound_of_commitAttachable
    (h : CommitAttachable R slice simulator target) :
    Tile.Simulation.Simulation.PaperOneStepCommitSound R slice simulator target := by
  intro before after hbefore event alpha halpha hdecode
  have hafter : after.1 = before.1.place event.position event.tile :=
    event_after_val simulator event
  have hsub : Configuration.IsSubconfiguration before.1 after.1 :=
    event_isSubconfiguration simulator event
  by_cases hall : ∀ y, R.represented slice after.1 y = R.represented slice before.1 y
  · exact Or.inl (funext hall).symm
  · right
    push_neg at hall
    obtain ⟨x, hx⟩ := hall
    have hbeforeX : R.represented slice before.1 x = none := by
      cases hb : R.represented slice before.1 x with
      | none => rfl
      | some v =>
          have hkeep := R.represented_mono slice hsub x v hb
          rw [hb] at hx
          exact absurd hkeep hx
    cases ha : R.represented slice after.1 x with
    | none =>
        rw [ha, hbeforeX] at hx
        exact absurd rfl hx
    | some t =>
        have hcan := h event hbefore x t hbeforeX ha alpha halpha hdecode
        refine ⟨target.attachState alpha x t hcan, ?_,
          target.canAttach_oneStep alpha x t hcan⟩
        rw [System.attachState_val, hdecode]
        funext y
        by_cases hy : y = x
        · subst hy
          rw [Configuration.place_same, ha]
        · rw [Configuration.place_of_ne _ _ hy]
          by_contra hne
          refine hy ?_
          refine Tile.Blocks.represented_place_changes_at_most_one
            R slice before.1 event.position event.tile ?_ ?_
          · rw [← hafter]
            exact Ne.symm hne
          · rw [← hafter]
            exact hx

end RepresentationCommitSound

end Simulation

end Tile

namespace Tile.Simulation.RepresentationCommitSound

end Tile.Simulation.RepresentationCommitSound



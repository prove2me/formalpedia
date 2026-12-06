-- Prove2me | Definitions.hex_cd.hex_89.Def_Tile_Simulation_PaperSimulation
-- name    : Tile_Simulation_PaperSimulation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:07:32.75258+00:00
-- url     : https://prove2.me/theorems/cd895889-1b8e-434b-9328-7209b7738308
-- title:
--   Tile.Simulation.PaperSimulation
-- statement:
--   The paper's one-event simulation interfaces.
--
--   Definition layer of module `Tile.Simulation.PaperSimulation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/PaperSimulation.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_20.hex_4a.Def_Tile_Simulation_LocalStepFollows
import Definitions.hex_c8.hex_4c.Def_Tile_Simulation_ConstructiveImageSound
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

namespace Tile.Simulation.Simulation

open Tile.ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- One actual simulator placement is either representation-neutral or is an
immediate legal target step from every supplied matching producible target
state.  No image-soundness premise occurs here. -/
def PaperOneStepCommitSound
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.Producible before →
    simulator.OneStepEvent before after →
    ∀ alpha : target.State,
      target.Producible alpha →
      alpha.1 = R.represented slice before.1 →
        R.represented slice before.1 = R.represented slice after.1 ∨
          ∃ beta : target.State,
            beta.1 = R.represented slice after.1 ∧
              target.OneStep alpha beta

variable
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- The relative C7 event theorem supplies the constructive one-step bridge
without any represented-image premise. -/
theorem constructiveDecodedStep_of_paperOneStepCommitSound
    (hcommit : PaperOneStepCommitSound R slice simulator target) :
    Tile.Simulation.ConstructiveImageSound.ConstructiveDecodedStep
      R slice simulator target := by
  intro before after hbefore hevent alpha halpha hdecode
  rcases hcommit hbefore hevent alpha halpha hdecode with
    hstutter | hprogress
  · refine ⟨alpha, halpha, ?_, Relation.ReflTransGen.refl⟩
    exact hdecode.trans hstutter
  · rcases hprogress with ⟨beta, hbeta, hstep⟩
    have hfinite : target.FiniteProduces alpha beta :=
      Relation.ReflTransGen.single hstep
    have hbetaProducible : target.Producible beta :=
      halpha.trans target (Or.inl hfinite)
    exact ⟨beta, hbetaProducible, hbeta, hfinite⟩

/-- Seed decoding plus relative C7 yields represented-image soundness for all
finite-or-omega simulator-producible states. -/
theorem representedImageSound_of_paperOneStepCommitSound
    (hseed : Tile.Simulation.ConstructiveImageSound.DecodedSeedWitness
      R slice simulator target)
    (hcommit : PaperOneStepCommitSound R slice simulator target) :
    Tile.Simulation.LocalStepFollows.RepresentedImageSound
      R slice simulator target := by
  intro source hsource
  exact Tile.Simulation.ConstructiveImageSound.image_sound
    hseed (constructiveDecodedStep_of_paperOneStepCommitSound hcommit)
    source hsource

/-- After image soundness has been derived, choose a matching target state and
adapt relative C7 to the generic unconditional event classifier. -/
theorem representedOneStepClassifier_of_paperOneStepCommitSound
    (hsound : Tile.Simulation.LocalStepFollows.RepresentedImageSound
      R slice simulator target)
    (hcommit : PaperOneStepCommitSound R slice simulator target) :
    Tile.Simulation.LocalStepFollows.RepresentedOneStepClassifier
      R slice simulator target := by
  intro before after hbefore hevent
  obtain ⟨alpha, halpha, hdecode⟩ := hsound before hbefore
  rcases hcommit hbefore hevent alpha halpha hdecode with
    hstutter | hprogress
  · exact Or.inl hstutter
  · rcases hprogress with ⟨beta, hbeta, hstep⟩
    exact Or.inr ⟨alpha, beta, hdecode, hbeta, hstep⟩

/-- Given concrete decoded-seed and commit producers for the same simulator,
representation, slice, and target, the generic constructive-image and one-step
bridges imply the paper's broad source-facing `Follows` clause. -/
theorem follows_of_paperOneStepCommitSound
    (hseed : Tile.Simulation.ConstructiveImageSound.DecodedSeedWitness
      R slice simulator target)
    (hcommit : PaperOneStepCommitSound R slice simulator target) :
    Tile.Simulation.Follows R slice simulator target := by
  have hsound := representedImageSound_of_paperOneStepCommitSound
    hseed hcommit
  have hclassify := representedOneStepClassifier_of_paperOneStepCommitSound
    hsound hcommit
  exact Tile.Simulation.LocalStepFollows.follows_of_classifier
    hsound hclassify

end Tile.Simulation.Simulation



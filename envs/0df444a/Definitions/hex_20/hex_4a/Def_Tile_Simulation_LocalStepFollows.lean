-- Prove2me | Definitions.hex_20.hex_4a.Def_Tile_Simulation_LocalStepFollows
-- name    : Tile_Simulation_LocalStepFollows
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:59:55.399733+00:00
-- url     : https://prove2.me/theorems/204a0797-9dce-43f7-9df9-436fd6dee0fb
-- title:
--   Tile.Simulation.LocalStepFollows
-- statement:
--   From exact local represented steps to full `Follows`.
--
--   Definition layer of module `Tile.Simulation.LocalStepFollows` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/LocalStepFollows.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_ec.hex_18.Def_Tile_Simulation_Dynamics
import Definitions.hex_3a.hex_1f.Def_Tile_ATAM_Transitivity_part2
import Definitions.hex_a3.hex_83.Def_Tile_ATAM_FiniteBlockChain_part2
import Definitions.hex_7d.hex_eb.Def_Tile_Blocks_Representation_part2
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

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Finite production between raw configurations, witnessed by legal system
states. This prevents a finite simulator prefix from being certified only by
an unrelated target omega witness. -/
def RawFiniteProduces (S : System d Label)
    (before after : RawAssembly d (GluePort Label)) : Prop :=
  ∃ beforeState afterState : S.State,
    beforeState.1 = before ∧
      afterState.1 = after ∧
        S.FiniteProduces beforeState afterState

namespace RawFiniteProduces

/-- Reflexivity on a raw configuration already known to be a producible legal
state value. -/
theorem refl_of_rawProducible
    {S : System d Label}
    {assembly : RawAssembly d (GluePort Label)}
    (hassembly : S.RawProducible assembly) :
    S.RawFiniteProduces assembly assembly := by
  rcases hassembly with ⟨state, _hproducible, hstate⟩
  exact ⟨state, state, hstate, hstate,
    S.dynamics.produces_refl state⟩

/-- Finite raw production is transitive. The middle raw equality identifies
the two legal middle-state witnesses by subtype extensionality. -/
theorem trans
    {S : System d Label}
    {first middle last : RawAssembly d (GluePort Label)}
    (hfirst : S.RawFiniteProduces first middle)
    (hsecond : S.RawFiniteProduces middle last) :
    S.RawFiniteProduces first last := by
  rcases hfirst with
    ⟨firstState, middleLeft, hfirstRaw, hmiddleLeft, hleft⟩
  rcases hsecond with
    ⟨middleRight, lastState, hmiddleRight, hlastRaw, hright⟩
  have hmiddle : middleLeft = middleRight := by
    apply Subtype.ext
    exact hmiddleLeft.trans hmiddleRight.symm
  subst middleRight
  exact ⟨firstState, lastState, hfirstRaw, hlastRaw,
    hleft.trans hright⟩

/-- A finite raw witness may be transported to any two legal states with the
same endpoint raw assemblies. -/
theorem between_states
    {S : System d Label}
    {before after : RawAssembly d (GluePort Label)}
    (h : S.RawFiniteProduces before after)
    {beforeState afterState : S.State}
    (hbefore : beforeState.1 = before)
    (hafter : afterState.1 = after) :
    S.FiniteProduces beforeState afterState := by
  rcases h with
    ⟨witnessBefore, witnessAfter, hwBefore, hwAfter, hfinite⟩
  have hbeforeState : beforeState = witnessBefore := by
    apply Subtype.ext
    exact hbefore.trans hwBefore.symm
  have hafterState : afterState = witnessAfter := by
    apply Subtype.ext
    exact hafter.trans hwAfter.symm
  cases hbeforeState
  cases hafterState
  exact hfinite

/-- Forgetting that the witness is finite gives the existing broad raw
production relation. -/
theorem toRawProduces
    {S : System d Label}
    {before after : RawAssembly d (GluePort Label)}
    (h : S.RawFiniteProduces before after) :
    S.RawProduces before after := by
  rcases h with
    ⟨beforeState, afterState, hbefore, hafter, hfinite⟩
  exact ⟨beforeState, afterState, hbefore, hafter,
    hfinite.toProduces S⟩

end RawFiniteProduces

/-- A raw endpoint pair corresponds to one actual target-system `OneStep`.
Unlike “one changed coordinate”, this existential packages legal target states
and the whole target attachment semantics without placing data fields in a
`Prop`-valued structure. -/
def RawOneStep (S : System d Label)
    (before after : RawAssembly d (GluePort Label)) : Prop :=
  ∃ beforeState afterState : S.State,
    beforeState.1 = before ∧ afterState.1 = after ∧
      S.OneStep beforeState afterState

namespace RawOneStep

/-- One genuine target step is a finite raw production. -/
theorem toRawFiniteProduces
    {S : System d Label}
    {before after : RawAssembly d (GluePort Label)}
    (h : S.RawOneStep before after) :
    S.RawFiniteProduces before after := by
  rcases h with ⟨beforeState, afterState, hbefore, hafter, hstep⟩
  exact ⟨beforeState, afterState, hbefore, hafter,
    Relation.ReflTransGen.single hstep⟩

end RawOneStep

end System

end ATAM

namespace Simulation

namespace LocalStepFollows

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

variable
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- Every represented simulator-producible image is the raw value of a
producible legal target state. This is exactly `ProductionCore.sound`; it is
strictly weaker than `Follows`. -/
def RepresentedImageSound
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ source : simulator.State,
    simulator.Producible source →
      target.RawProducible (R.represented slice source.1)

/-- Exact semantic classifier for one actual physical event from a producible
simulator state. The second branch is one genuine target attachment, not merely
an endpoint Hamming-distance statement. -/
def RepresentedOneStepClassifier
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.Producible before →
    simulator.OneStepEvent before after →
      R.represented slice before.1 =
          R.represented slice after.1 ∨
        target.RawOneStep
          (R.represented slice before.1)
          (R.represented slice after.1)

/-- One simulator step contributes either target reflexivity or one genuine
target step. -/
theorem rawFinite_of_oneStep
    (hsound : RepresentedImageSound R slice simulator target)
    (hclassify : RepresentedOneStepClassifier R slice simulator target)
    {before after : simulator.State}
    (hbefore : simulator.Producible before)
    (hstep : simulator.OneStep before after) :
    target.RawFiniteProduces
      (R.represented slice before.1)
      (R.represented slice after.1) := by
  rcases hclassify hbefore (hstep.event simulator) with
    hstutter | htarget
  · rcases hsound before hbefore with
      ⟨targetState, _htargetProducible, hdecode⟩
    exact ⟨targetState, targetState, hdecode,
      hdecode.trans hstutter,
      target.dynamics.produces_refl targetState⟩
  · exact ATAM.System.RawOneStep.toRawFiniteProduces htarget

/-- Every finite simulator production is represented by a finite target
production. -/
theorem finiteProduces_sound
    (hsound : RepresentedImageSound R slice simulator target)
    (hclassify : RepresentedOneStepClassifier R slice simulator target)
    {before after : simulator.State}
    (hbefore : simulator.Producible before)
    (hproduce : simulator.FiniteProduces before after) :
    target.RawFiniteProduces
      (R.represented slice before.1)
      (R.represented slice after.1) := by
  change Relation.ReflTransGen simulator.OneStep before after at hproduce
  induction hproduce with
  | refl =>
      exact ATAM.System.RawFiniteProduces.refl_of_rawProducible
        (hsound before hbefore)
  | @tail middle finish hprefix hstep ih =>
      have hmiddle : simulator.Producible middle :=
        hbefore.trans simulator
          (ATAM.System.FiniteProduces.toProduces simulator hprefix)
      exact ATAM.System.RawFiniteProduces.trans ih
        (rawFinite_of_oneStep hsound hclassify hmiddle hstep)

/-- Every finite stage of an omega run from a simulator-producible start is
again simulator-producible. If the start itself was obtained by omega growth,
this invokes the repository's productive `Produces.trans`; it does not append
an ordinal tail by assumption. -/
theorem omegaStage_producible
    {start : simulator.State}
    (hstart : simulator.Producible start)
    (run : simulator.OmegaSequence start)
    (n : ℕ) :
    simulator.Producible (run.state n) :=
  hstart.trans simulator
    (ATAM.System.FiniteProduces.toProduces simulator
      (run.finiteProduces_state n))

/-- Select one producible legal target state whose raw value is the represented
simulator stage. Choice is proof-level only; no executable compiler data or
scheduler is selected. -/
noncomputable def targetStateAt
    (hsound : RepresentedImageSound R slice simulator target)
    {start : simulator.State}
    (hstart : simulator.Producible start)
    (run : simulator.OmegaSequence start)
    (n : ℕ) : target.State :=
  Classical.choose
    (hsound (run.state n) (omegaStage_producible hstart run n))

@[simp]
theorem targetStateAt_raw
    (hsound : RepresentedImageSound R slice simulator target)
    {start : simulator.State}
    (hstart : simulator.Producible start)
    (run : simulator.OmegaSequence start)
    (n : ℕ) :
    (targetStateAt hsound hstart run n).1 =
      R.represented slice (run.state n).1 := by
  unfold targetStateAt
  exact (Classical.choose_spec
    (hsound (run.state n) (omegaStage_producible hstart run n))).2

/-- Coherent target boundary states on the simulator omega clock. Each clock
interval is a finite target block, possibly reflexive. -/
noncomputable def omegaTargetChain
    (hsound : RepresentedImageSound R slice simulator target)
    (hclassify : RepresentedOneStepClassifier R slice simulator target)
    {start : simulator.State}
    (hstart : simulator.Producible start)
    (run : simulator.OmegaSequence start) :
    target.FiniteBlockChain (targetStateAt hsound hstart run 0) where
  boundary n := targetStateAt hsound hstart run n
  boundary_zero := rfl
  block n :=
    ATAM.System.RawFiniteProduces.between_states
      (rawFinite_of_oneStep hsound hclassify
        (omegaStage_producible hstart run n) (run.step n))
      (targetStateAt_raw hsound hstart run n)
      (targetStateAt_raw hsound hstart run (n + 1))

/-- The raw union of the selected target boundary chain is exactly the
representation of the simulator omega limit.


This is the only continuity step. It is discharged by the current
`Representation.representedOmega_limit`; no extra continuity premise is hidden
in the classifier. -/
theorem targetChain_limit_eq_representedLimit
    (hsound : RepresentedImageSound R slice simulator target)
    (hclassify : RepresentedOneStepClassifier R slice simulator target)
    {start : simulator.State}
    (hstart : simulator.Producible start)
    (run : simulator.OmegaSequence start) :
    (omegaTargetChain hsound hclassify hstart run).limitRaw =
      R.represented slice (run.limitState simulator).1 := by
  let chain := omegaTargetChain hsound hclassify hstart run
  let representedChain :=
    R.representedOmega slice (run.toOmegaChain simulator)
  change chain.limitRaw =
    R.represented slice (run.limitState simulator).1
  have hstage (n : ℕ) :
      (chain.boundary n).1 = representedChain.state n := by
    change (targetStateAt hsound hstart run n).1 =
      R.represented slice (run.state n).1
    exact targetStateAt_raw hsound hstart run n
  have hlimit : chain.limitRaw = representedChain.limit := by
    apply Configuration.IsSubconfiguration.antisymm
    · apply chain.toOmegaChain.limit_least
      intro n
      change Configuration.IsSubconfiguration
        (chain.boundary n).1 representedChain.limit
      have hle := representedChain.stage_le_limit n
      rw [← hstage n] at hle
      exact hle
    · apply representedChain.limit_least
      intro n
      have hle := chain.toOmegaChain.stage_le_limit n
      change Configuration.IsSubconfiguration
        (chain.boundary n).1 chain.limitRaw at hle
      rw [hstage n] at hle
      exact hle
  calc
    chain.limitRaw = representedChain.limit := hlimit
    _ = R.represented slice (run.toOmegaChain simulator).limit := by
      simpa [representedChain] using
        R.representedOmega_limit slice (run.toOmegaChain simulator)
    _ = R.represented slice (run.limitState simulator).1 := rfl

/-- A strict simulator omega run is represented by a finite-or-strict-omega
target production. Stuttering target blocks are compressed by the existing
finite-block-chain theorem. -/
theorem omegaSequence_sound
    (hsound : RepresentedImageSound R slice simulator target)
    (hclassify : RepresentedOneStepClassifier R slice simulator target)
    {start : simulator.State}
    (hstart : simulator.Producible start)
    (run : simulator.OmegaSequence start) :
    target.RawProduces
      (R.represented slice start.1)
      (R.represented slice (run.limitState simulator).1) := by
  let chain := omegaTargetChain hsound hclassify hstart run
  rcases chain.exists_produces_limit with
    ⟨finish, hproduce, hfinish⟩
  refine ⟨chain.boundary 0, finish, ?_, ?_, hproduce⟩
  · calc
      (chain.boundary 0).1 =
          R.represented slice (run.state 0).1 := by
        change (targetStateAt hsound hstart run 0).1 =
          R.represented slice (run.state 0).1
        exact targetStateAt_raw hsound hstart run 0
      _ = R.represented slice start.1 := by
        rw [run.start]
  · calc
      finish.1 = chain.limitRaw := hfinish
      _ = R.represented slice (run.limitState simulator).1 := by
        simpa [chain] using
          targetChain_limit_eq_representedLimit
            hsound hclassify hstart run

/-- Full finite-or-omega production soundness. The explicit producibility proof
for the finish is part of the source `Follows` clause but is not needed by this
closure argument. -/
theorem produces_sound
    (hsound : RepresentedImageSound R slice simulator target)
    (hclassify : RepresentedOneStepClassifier R slice simulator target)
    {before after : simulator.State}
    (hbefore : simulator.Producible before)
    (_hafter : simulator.Producible after)
    (hproduce : simulator.Produces before after) :
    target.RawProduces
      (R.represented slice before.1)
      (R.represented slice after.1) := by
  rcases hproduce with hfinite | homega
  · exact ATAM.System.RawFiniteProduces.toRawProduces
      (finiteProduces_sound hsound hclassify hbefore hfinite)
  · rcases homega with ⟨run, hresult⟩
    subst after
    exact omegaSequence_sound hsound hclassify hbefore run

/-- The smallest generic bridge to the exact current `Simulation.Follows`. -/
theorem follows_of_classifier
    (hsound : RepresentedImageSound R slice simulator target)
    (hclassify : RepresentedOneStepClassifier R slice simulator target) :
    Follows R slice simulator target := by
  intro before after hbefore hafter hproduce
  exact produces_sound hsound hclassify hbefore hafter hproduce

end LocalStepFollows

end Simulation

end Tile



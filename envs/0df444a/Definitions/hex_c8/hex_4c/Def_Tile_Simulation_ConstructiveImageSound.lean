-- Prove2me | Definitions.hex_c8.hex_4c.Def_Tile_Simulation_ConstructiveImageSound
-- name    : Tile_Simulation_ConstructiveImageSound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:59:49.194117+00:00
-- url     : https://prove2.me/theorems/c84c7d99-77dc-4606-82c7-0f41548ce5c5
-- title:
--   Tile.Simulation.ConstructiveImageSound
-- statement:
--   Constructive image soundness from seed + one-step witnesses.
--
--   Definition layer of module `Tile.Simulation.ConstructiveImageSound` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/ConstructiveImageSound.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_3a.hex_1f.Def_Tile_ATAM_Transitivity_part2
import Definitions.hex_a3.hex_83.Def_Tile_ATAM_FiniteBlockChain_part2
import Definitions.hex_1b.hex_01.Def_Tile_Simulation_Productions
import Definitions.hex_6b.hex_96.Def_Tile_ATAM_Terminal_part2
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

set_option autoImplicit false

namespace Tile.Simulation.ConstructiveImageSound

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- The seed's decoded image has a producible target witness. -/
def DecodedSeedWitness
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∃ alpha : target.State,
    target.Producible alpha ∧
      alpha.1 = R.represented slice simulator.seed

/-- Every genuine simulator one-step event lifts to a target finite
production from any matching target state. -/
def ConstructiveDecodedStep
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
      ∃ beta : target.State,
        target.Producible beta ∧
          beta.1 = R.represented slice after.1 ∧
            target.FiniteProduces alpha beta

variable
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- A finite simulator production preserves the target witness. -/
theorem witness_of_finiteProduces
    (hstep_con : ConstructiveDecodedStep R slice simulator target)
    {start finish : simulator.State}
    (hstart : simulator.Producible start)
    (hprod : simulator.FiniteProduces start finish)
    {alpha : target.State}
    (halpha : target.Producible alpha)
    (hdecode : alpha.1 = R.represented slice start.1) :
    ∃ beta : target.State,
      target.Producible beta ∧
        beta.1 = R.represented slice finish.1 ∧
          target.FiniteProduces alpha beta := by
  induction hprod generalizing alpha with
  | refl => exact ⟨alpha, halpha, hdecode, Relation.ReflTransGen.refl⟩
  | tail hprefix hstep ih =>
      have hmid_prod : simulator.Producible _ :=
        hstart.trans simulator (Or.inl hprefix)
      obtain ⟨gamma, hgamma_prod, hgamma_decode, hag⟩ :=
        ih halpha hdecode
      obtain ⟨beta, hbeta_prod, hbeta_decode, hgb⟩ :=
        hstep_con hmid_prod (hstep.event simulator)
          gamma hgamma_prod hgamma_decode
      exact ⟨beta, hbeta_prod, hbeta_decode, hag.trans hgb⟩

/-- Finitely producible simulator states have raw-producible target images. -/
theorem image_sound_finite
    (hseed : DecodedSeedWitness R slice simulator target)
    (hstep_con : ConstructiveDecodedStep R slice simulator target)
    {source : simulator.State}
    (hprod : simulator.FiniteProduces simulator.seedState source) :
    target.RawProducible (R.represented slice source.1) := by
  obtain ⟨alpha0, halpha0_prod, halpha0_decode⟩ := hseed
  obtain ⟨beta, hbeta_prod, hbeta_decode, _⟩ :=
    witness_of_finiteProduces hstep_con
      (System.seed_producible simulator) hprod halpha0_prod halpha0_decode
  exact ⟨beta, hbeta_prod, hbeta_decode⟩

/-- A target state witnessing the represented image of one finite stage of a
simulator omega run. -/
noncomputable def finiteTargetStateAt
    (hseed : DecodedSeedWitness R slice simulator target)
    (hstep_con : ConstructiveDecodedStep R slice simulator target)
    (run : simulator.OmegaSequence simulator.seedState)
    (n : ℕ) : target.State :=
  Classical.choose
    (image_sound_finite hseed hstep_con (run.finiteProduces_state n))

theorem finiteTargetStateAt_producible
    (hseed : DecodedSeedWitness R slice simulator target)
    (hstep_con : ConstructiveDecodedStep R slice simulator target)
    (run : simulator.OmegaSequence simulator.seedState)
    (n : ℕ) :
    target.Producible (finiteTargetStateAt hseed hstep_con run n) := by
  unfold finiteTargetStateAt
  exact (Classical.choose_spec
    (image_sound_finite hseed hstep_con (run.finiteProduces_state n))).1

@[simp]
theorem finiteTargetStateAt_raw
    (hseed : DecodedSeedWitness R slice simulator target)
    (hstep_con : ConstructiveDecodedStep R slice simulator target)
    (run : simulator.OmegaSequence simulator.seedState)
    (n : ℕ) :
    (finiteTargetStateAt hseed hstep_con run n).1 =
      R.represented slice (run.state n).1 := by
  unfold finiteTargetStateAt
  exact (Classical.choose_spec
    (image_sound_finite hseed hstep_con (run.finiteProduces_state n))).2

/-- Consecutive represented simulator stages form coherent finite target
production blocks. -/
noncomputable def targetBlockChain
    (hseed : DecodedSeedWitness R slice simulator target)
    (hstep_con : ConstructiveDecodedStep R slice simulator target)
    (run : simulator.OmegaSequence simulator.seedState) :
    target.FiniteBlockChain (finiteTargetStateAt hseed hstep_con run 0) where
  boundary n := finiteTargetStateAt hseed hstep_con run n
  boundary_zero := rfl
  block n := by
    have hbefore : simulator.Producible (run.state n) :=
      simulator.seed_producible.trans simulator
        (System.FiniteProduces.toProduces simulator
          (run.finiteProduces_state n))
    obtain ⟨beta, _hbeta_prod, hbeta_raw, hproduce⟩ :=
      hstep_con hbefore ((run.step n).event simulator)
        (finiteTargetStateAt hseed hstep_con run n)
        (finiteTargetStateAt_producible hseed hstep_con run n)
        (finiteTargetStateAt_raw hseed hstep_con run n)
    have hbeta_eq :
        beta = finiteTargetStateAt hseed hstep_con run (n + 1) := by
      apply Subtype.ext
      exact hbeta_raw.trans
        (finiteTargetStateAt_raw hseed hstep_con run (n + 1)).symm
    rw [hbeta_eq] at hproduce
    exact hproduce

/-- The union of the coherent target block chain is exactly the represented
image of the simulator omega limit. -/
theorem targetBlockChain_limit_eq_representedLimit
    (hseed : DecodedSeedWitness R slice simulator target)
    (hstep_con : ConstructiveDecodedStep R slice simulator target)
    (run : simulator.OmegaSequence simulator.seedState) :
    (targetBlockChain hseed hstep_con run).limitRaw =
      R.represented slice (run.limitState simulator).1 := by
  let chain := targetBlockChain hseed hstep_con run
  let representedChain := R.representedOmega slice (run.toOmegaChain simulator)
  change chain.limitRaw = R.represented slice (run.limitState simulator).1
  have hstage (n : ℕ) :
      (chain.boundary n).1 = representedChain.state n := by
    change (finiteTargetStateAt hseed hstep_con run n).1 =
      R.represented slice (run.state n).1
    exact finiteTargetStateAt_raw hseed hstep_con run n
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
      change (R.representedOmega slice
        (run.toOmegaChain simulator)).limit = _
      exact R.representedOmega_limit slice (run.toOmegaChain simulator)
    _ = R.represented slice (run.limitState simulator).1 := rfl

/-- An omega-producible simulator state has a producible represented target
image. -/
theorem image_sound_omega
    (hseed : DecodedSeedWitness R slice simulator target)
    (hstep_con : ConstructiveDecodedStep R slice simulator target)
    (run : simulator.OmegaSequence simulator.seedState) :
    target.RawProducible
      (R.represented slice (run.limitState simulator).1) := by
  let chain := targetBlockChain hseed hstep_con run
  rcases chain.exists_produces_limit with ⟨finish, hproduce, hfinish⟩
  have hinitial : target.Producible (chain.boundary 0) := by
    exact finiteTargetStateAt_producible hseed hstep_con run 0
  have hfinishProducible : target.Producible finish :=
    hinitial.trans target hproduce
  refine ⟨finish, hfinishProducible, ?_⟩
  calc
    finish.1 = chain.limitRaw := hfinish
    _ = R.represented slice (run.limitState simulator).1 := by
      exact targetBlockChain_limit_eq_representedLimit hseed hstep_con run

/-- Seed soundness and the constructive one-step bridge imply image soundness
for every finite-or-omega simulator-producible state. -/
theorem image_sound
    (hseed : DecodedSeedWitness R slice simulator target)
    (hstep_con : ConstructiveDecodedStep R slice simulator target)
    (source : simulator.State)
    (hprod : simulator.Producible source) :
    target.RawProducible (R.represented slice source.1) := by
  change simulator.Produces simulator.seedState source at hprod
  rcases hprod with hfinite | homega
  · exact image_sound_finite hseed hstep_con hfinite
  · rcases homega with ⟨run, hresult⟩
    subst source
    exact image_sound_omega hseed hstep_con run

end Tile.Simulation.ConstructiveImageSound



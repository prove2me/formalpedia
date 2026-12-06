-- Prove2me | Definitions.hex_79.hex_27.Def_Tile_Simulation_CanonicalSimulation
-- name    : Tile_Simulation_CanonicalSimulation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:00:08.930373+00:00
-- url     : https://prove2.me/theorems/7927b6fa-ecf4-4b59-a5a1-1c13ed08ce0e
-- title:
--   Tile.Simulation.CanonicalSimulation
-- statement:
--   Canonical fibers as a complete simulation certificate.
--
--   Definition layer of module `Tile.Simulation.CanonicalSimulation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/CanonicalSimulation.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_15.hex_e4.Def_Tile_Simulation_Dynamics_part2
import Definitions.hex_3a.hex_1f.Def_Tile_ATAM_Transitivity_part2
import Definitions.hex_8f.hex_45.Def_Tile_ATAM_TerminalExtension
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

namespace Tile

namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- A coherent family of canonical representatives over all target fibers.

The `forward` field is stronger than the source models clause: a target
continuation must end in the next canonical fiber, rather than merely at an
arbitrary realization with the correct decoding.  The `cofinal` field has the
source-required direction `canonical → arbitrary`; it never rolls a monotone
assembly backward. -/
structure CanonicalFiberFamily
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) where
  /-- Construction-defined branch-neutral representatives in each fiber. -/
  reps : target.State → Set simulator.State
  /-- Every target-producible fiber has a selected representative. -/
  inhabited : ∀ alpha : target.State, target.Producible alpha →
    (reps alpha).Nonempty
  /-- Selected representatives are genuinely producible and decode exactly. -/
  typed : ∀ {alpha : target.State}, target.Producible alpha →
    ∀ source ∈ reps alpha,
      simulator.Producible source ∧
        R.represented slice source.1 = alpha.1
  /-- Every target continuation lifts between canonical fibers. -/
  forward : ∀ {alpha beta : target.State},
    target.Producible alpha → target.Produces alpha beta →
      ∀ source ∈ reps alpha,
        ∃ finish ∈ reps beta, simulator.Produces source finish
  /-- A canonical representative lies below every realization in its fiber. -/
  cofinal : ∀ {alpha : target.State} {realization : simulator.State},
    target.Producible alpha → simulator.Producible realization →
      R.represented slice realization.1 = alpha.1 →
        ∃ source ∈ reps alpha, simulator.Produces source realization

namespace CanonicalFiberFamily

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

/-- Canonical-fiber inhabitedness supplies the missing direction of
producible-image coverage. -/
theorem image_complete
    (fibers : CanonicalFiberFamily R slice simulator target)
    {alpha : target.State} (halpha : target.Producible alpha) :
    ∃ source : simulator.State,
      simulator.Producible source ∧
        R.represented slice source.1 = alpha.1 := by
  rcases fibers.inhabited alpha halpha with ⟨source, hsource⟩
  exact ⟨source, fibers.typed halpha source hsource⟩

/-- A hereditary canonical family implies the literal models clause.

The proof first builds the cofinal normal form.  Landing back in `reps beta`
provides both producibility and the exact decoding of every lifted finish;
fiber cofinality supplies the backward source clause via the already-certified
equivalence in `Dynamics`. -/
theorem models
    (fibers : CanonicalFiberFamily R slice simulator target) :
    Models R slice simulator target := by
  apply (models_iff_cofinalModels R slice simulator target).mpr
  intro alpha halpha
  refine ⟨{
    reps := fibers.reps alpha
    typed := ?_
    forward := ?_
    cofinal := ?_ }⟩
  · intro source hsource
    exact fibers.typed halpha source hsource
  · intro beta hbeta halphaBeta source hsource
    rcases fibers.forward halpha halphaBeta source hsource with
      ⟨finish, hfinish, hsourceFinish⟩
    have hfinishTyped := fibers.typed hbeta finish hfinish
    exact ⟨finish, hfinishTyped.1, hfinishTyped.2, hsourceFinish⟩
  · intro realization hrealization hdecode
    exact fibers.cofinal halpha hrealization hdecode

end CanonicalFiberFamily

/-- Construction obligations sufficient for full intrinsic simulation.

Only the two soundness directions are primitive fields.  Target coverage and
terminal coverage are derived from the canonical fibers.  The terminal proof
uses the generic maximal-chain finite-or-strict-omega extension and target
terminal rigidity; it assumes neither a preferred local schedule nor fairness
of arbitrary runs. -/
structure CanonicalSimulationCertificate
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) where
  /-- Every simulator-producible state decodes to a target-producible state. -/
  image_sound : ∀ source : simulator.State, simulator.Producible source →
    target.RawProducible (R.represented slice source.1)
  /-- Every terminal simulator result decodes to a terminal target result. -/
  terminal_sound : ∀ source : simulator.State,
    simulator.Producible source → simulator.Terminal source →
      target.RawTerminal (R.represented slice source.1)
  /-- Every simulator-producible state satisfies repaired clean mapping. -/
  clean : ∀ source : simulator.State, simulator.Producible source →
    R.MapsCleanly slice source.1
  /-- Every simulator production maps to a target production. -/
  follows : Follows R slice simulator target
  /-- The global branch-neutral and cofinal representative family. -/
  fibers : CanonicalFiberFamily R slice simulator target

namespace CanonicalSimulationCertificate

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

/-- Canonical inhabitedness derives target-to-simulator production coverage. -/
theorem image_complete
    (certificate : CanonicalSimulationCertificate R slice simulator target)
    {alpha : target.State} (halpha : target.Producible alpha) :
    ∃ source : simulator.State,
      simulator.Producible source ∧
        R.represented slice source.1 = alpha.1 :=
  certificate.fibers.image_complete halpha

/-- Every target-producible terminal state has a terminal simulator preimage.

Start from a canonical representative, use the generic maximal-chain theorem
to obtain a finite-or-strict-omega terminal extension, and apply `follows`.
No scheduler or fairness hypothesis is used.  Since the represented target
state is already terminal, its represented descendant must be the same state. -/
theorem terminal_complete
    (certificate : CanonicalSimulationCertificate R slice simulator target)
    {alpha : target.State} (halpha : target.Producible alpha)
    (hterminal : target.Terminal alpha) :
    ∃ finish : simulator.State,
      simulator.Producible finish ∧ simulator.Terminal finish ∧
        R.represented slice finish.1 = alpha.1 := by
  rcases certificate.image_complete halpha with
    ⟨source, hsourceProducible, hsourceDecode⟩
  rcases simulator.exists_terminalExtension source with
    ⟨finish, hsourceFinish, hfinishTerminal⟩
  have hfinishProducible : simulator.Producible finish :=
    hsourceProducible.trans simulator hsourceFinish
  rcases certificate.follows hsourceProducible hfinishProducible
      hsourceFinish with
    ⟨beforeTarget, afterTarget, hbeforeRaw, hafterRaw, htargetStep⟩
  have hbeforeEq : beforeTarget = alpha := by
    apply Subtype.ext
    exact hbeforeRaw.trans hsourceDecode
  subst beforeTarget
  have hafterEq : afterTarget = alpha :=
    hterminal.eq_of_produces target htargetStep
  subst afterTarget
  exact ⟨finish, hfinishProducible, hfinishTerminal, hafterRaw.symm⟩

/-- The certificate derives the complete image equalities of Definition 2.1 (MPSTWW14, long
version). -/
theorem equivalentProductions
    (certificate : CanonicalSimulationCertificate R slice simulator target) :
    EquivalentProductions R slice simulator target where
  producible_images := by
    ext raw
    constructor
    · rintro ⟨source, hsource, hraw⟩
      change target.RawProducible raw
      simpa only [hraw] using certificate.image_sound source hsource
    · rintro ⟨alpha, halpha, hraw⟩
      rcases certificate.image_complete halpha with
        ⟨source, hsource, hdecode⟩
      exact ⟨source, hsource, hdecode.trans hraw⟩
  terminal_images := by
    ext raw
    constructor
    · rintro ⟨source, hsource, hterminal, hraw⟩
      change target.RawTerminal raw
      simpa only [hraw] using
        certificate.terminal_sound source hsource hterminal
    · rintro ⟨alpha, halpha, hterminal, hraw⟩
      rcases certificate.terminal_complete halpha hterminal with
        ⟨finish, hfinish, hfinishTerminal, hdecode⟩
      exact ⟨finish, hfinish, hfinishTerminal, hdecode.trans hraw⟩
  clean := certificate.clean

/-- A canonical simulation certificate closes Definitions 2.1--2.4. -/
theorem simulates
    (certificate : CanonicalSimulationCertificate R slice simulator target) :
    Simulates R slice simulator target where
  equivalentProductions := certificate.equivalentProductions
  follows := certificate.follows
  models := certificate.fibers.models

end CanonicalSimulationCertificate

end Simulation

end Tile



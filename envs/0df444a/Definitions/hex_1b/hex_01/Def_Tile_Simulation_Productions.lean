-- Prove2me | Definitions.hex_1b.hex_01.Def_Tile_Simulation_Productions
-- name    : Tile_Simulation_Productions
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:15:32.390431+00:00
-- url     : https://prove2.me/theorems/1b017fc8-a7e1-4044-b558-fb564a735473
-- title:
--   Tile.Simulation.Productions
-- statement:
--   Raw production images and equivalent productions.
--
--   Definition layer of module `Tile.Simulation.Productions` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Simulation/Productions.lean

import Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal
import Definitions.hex_21.hex_25.Def_Tile_Blocks_Clean

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Production between raw configurations, witnessed by legal system states. -/
def RawProduces (S : System d Label)
    (before after : RawAssembly d (GluePort Label)) : Prop :=
  ∃ beforeState afterState : S.State,
    beforeState.1 = before ∧ afterState.1 = after ∧
      S.Produces beforeState afterState

/-- A raw configuration is the value of a producible legal state. -/
def RawProducible (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∃ state : S.State, S.Producible state ∧ state.1 = assembly

/-- A raw configuration is the value of a producible terminal legal state. -/
def RawTerminal (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∃ state : S.State,
    S.Producible state ∧ S.Terminal state ∧ state.1 = assembly

/-- The source set `A[S]`, presented as raw configurations. -/
def producibleAssemblies (S : System d Label) :
    Set (RawAssembly d (GluePort Label)) :=
  {assembly | S.RawProducible assembly}

/-- The source set of producible terminal assemblies. -/
def terminalAssemblies (S : System d Label) :
    Set (RawAssembly d (GluePort Label)) :=
  {assembly | S.RawTerminal assembly}

end System

end ATAM

namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- Raw target configurations obtained from simulator-producible states. -/
def representedProducible
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel) :
    Set (RawAssembly targetDim (GluePort TargetLabel)) :=
  {target | ∃ source : simulator.State,
    simulator.Producible source ∧
      R.represented slice source.1 = target}

/-- Raw target configurations obtained from terminal simulator-producible
states. -/
def representedTerminal
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel) :
    Set (RawAssembly targetDim (GluePort TargetLabel)) :=
  {target | ∃ source : simulator.State,
    simulator.Producible source ∧ simulator.Terminal source ∧
      R.represented slice source.1 = target}

/-- The exact production/clean fragment used by the negative lower bound.
It deliberately omits terminal-image equality and step/fiber simulation:
those stronger clauses play no role in selecting the critical source run. -/
structure ProductionCore
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop where
  sound : ∀ source : simulator.State, simulator.Producible source →
    target.RawProducible (R.represented slice source.1)
  complete : ∀ targetState : target.State, target.Producible targetState →
    ∃ source : simulator.State,
      simulator.Producible source ∧
        R.represented slice source.1 = targetState.1
  clean : ∀ source : simulator.State, simulator.Producible source →
    R.MapsCleanly slice source.1

/-- Equivalent productions: Definition 2.1 of MPSTWW14 (Meunier et al., long version) under the typed
page-11 repair.  The three clauses (represented producible assemblies, represented terminal assemblies,
clean mapping) are also MW17 Appendix A, Definition A.1; MW17's own Definition 2.1 compares terminal
supports only (`MW17.EquivalentTerminalShapes`). -/
structure EquivalentProductions
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop where
  producible_images :
    representedProducible R slice simulator = target.producibleAssemblies
  terminal_images :
    representedTerminal R slice simulator = target.terminalAssemblies
  clean : ∀ source : simulator.State, simulator.Producible source →
    R.MapsCleanly slice source.1

namespace EquivalentProductions

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

end EquivalentProductions

end Simulation

end Tile



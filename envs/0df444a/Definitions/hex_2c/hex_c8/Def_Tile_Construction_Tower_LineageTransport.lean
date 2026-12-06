-- Prove2me | Definitions.hex_2c.hex_c8.Def_Tile_Construction_Tower_LineageTransport
-- name    : Tile_Construction_Tower_LineageTransport
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:46:25.214977+00:00
-- url     : https://prove2.me/theorems/2cc8dcc2-2b43-56ac-b91b-19d2aabf6c81
-- title:
--   Tile.Construction.Tower.LineageTransport
-- statement:
--   Algebra for the existing chosen-record inclusions of M3 §5.
--
--   Definition layer of module `Tile.Construction.Tower.LineageTransport` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Tower_LineageTransport_source_comp`, `Tile_Construction_Tower_LineageTransport_material_comp`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/LineageTransport.lean

import Definitions.hex_14.hex_e4.Def_Tile_Construction_Tower_LineageTransportEarly
import Theorems.hex_c7.hex_3f.Thm_Tile_Construction_Tower_LineageTransport_source_comp
import Theorems.hex_dd.hex_bb.Thm_Tile_Construction_Tower_LineageTransport_material_comp

set_option autoImplicit false

namespace Tile.Construction.Tower.LineageTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

open Tile.Construction.Prefix.Source.SourceTransport

section RecordTransport

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancestryA : AuthenticatedAncestry rawA} {ancestryB : AuthenticatedAncestry rawB}
  {ancestryC : AuthenticatedAncestry rawC}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}

end RecordTransport

/-- Compose the two actual occurrence maps and their chosen-record
transports. No order on unrelated birth ranks is introduced. -/
def sourceEmbeddingComposition {first middle last : (simulator code hcode hseed).State}
    {before : SourceCertificate code hcode hseed first}
    {intermediate : SourceCertificate code hcode hseed middle}
    {after : SourceCertificate code hcode hseed last}
    (leading : SourceEmbedding before intermediate) (trailing :
        SourceEmbedding intermediate after) :
    SourceEmbedding before after where
  history := historyComposition leading.history trailing.history
  occurrence := trailing.occurrence ∘ leading.occurrence
  rank_eq := by
    intro child
    exact (trailing.rank_eq (leading.occurrence child)).trans
      (congrArg trailing.history.rankMap (leading.rank_eq child))
  node_eq := by
    intro child
    exact (trailing.node_eq (leading.occurrence child)).trans (leading.node_eq child)
  alias_eq := by
    intro child
    exact (trailing.alias_eq (leading.occurrence child)).trans (leading.alias_eq child)
  source := by
    intro child
    exact source_comp leading.history.rankMap trailing.history.rankMap _ _ _
      (leading.source child) (trailing.source (leading.occurrence child))
  parent := by
    intro child
    exact atom_comp leading.history.rankMap trailing.history.rankMap
      (leading.parent child) (trailing.parent (leading.occurrence child))
  direction := by
    intro child
    exact (trailing.direction (leading.occurrence child)).trans (leading.direction child)
  parent_occurrence := by
    intro child parent oldParent
    exact trailing.parent_occurrence (leading.occurrence child) (leading.occurrence parent)
      (leading.parent_occurrence child parent oldParent)
  parent_decoration := by
    intro child parent oldParent newParent
    have middleParent := leading.parent_occurrence child parent oldParent
    exact decoration_comp leading.history.rankMap trailing.history.rankMap
      (leading.parent_decoration child parent oldParent middleParent)
      (trailing.parent_decoration (leading.occurrence child) (leading.occurrence parent)
        middleParent newParent)
  material := by
    intro child target oldStage
    obtain ⟨middleTarget,middleStage,leadingMaterial⟩ := leading.material child target oldStage
    obtain ⟨newTarget,newStage,trailingMaterial⟩ :=
      trailing.material (leading.occurrence child) middleTarget middleStage
    exact ⟨newTarget,newStage,material_comp leading.history.rankMap trailing.history.rankMap
      leading.occurrence trailing.occurrence leadingMaterial trailingMaterial⟩

end

end Tile.Construction.Tower.LineageTransport



-- Prove2me | Definitions.hex_cb.hex_e8.Def_Tile_Construction_Tower_Embedding
-- name    : Tile_Construction_Tower_Embedding
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:25:33.791194+00:00
-- url     : https://prove2.me/theorems/cbe8983c-714f-4ea0-9a3c-1bb1fa0e8525
-- title:
--   Tile.Construction.Tower.Embedding
-- statement:
--   Stage inclusions into the tower's chosen level-snapshot certificate.
--
--   Definition layer of module `Tile.Construction.Tower.Embedding` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Tower_Sites_TowerData_material_cocone`, `Tile_Construction_Tower_Sites_TowerData_source_cocone`, `Tile_Construction_Tower_Sites_TowerData_decoration_cocone`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Embedding.lean

import Definitions.hex_3a.hex_86.Def_Tile_Construction_Tower_EmbeddingEarly
import Theorems.hex_bd.hex_b3.Thm_Tile_Construction_Tower_Sites_TowerData_material_cocone
import Definitions.hex_2a.hex_87.Def_Tile_Construction_Tower_LimitCertificate
import Theorems.hex_51.hex_bc.Thm_Tile_Construction_Tower_Sites_TowerData_source_cocone
import Theorems.hex_d8.hex_ce.Thm_Tile_Construction_Tower_Sites_TowerData_decoration_cocone

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.RecordReindex Tile.Construction.Tower.RecipeReindex

open Tile.Construction.Tower.HseKeptMaterials

open Tile.Construction.Tower.LineageTransport SourceMaterial Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Factor

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence}

variable {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancA : AuthenticatedAncestry rawA} {ancB : AuthenticatedAncestry rawB}
  {ancC : AuthenticatedAncestry rawC}

end Factor

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- The tower limit retains every actual stage certificate and chosen dependency. -/
def embeddingL (clean : CleanAndRootOwnership code hcode hseed) (n : Nat) :
    LineageEmb (T.cs n) (T.lineageL clean) where
  history := T.historyEmb n
  occurrence := T.occL n
  rank_eq := T.rank_occL n
  node_eq := T.placement_occL n
  alias_eq := T.alias_cocone n
  source := T.source_cocone n
  parent := T.parent_cocone n
  direction := T.direction_cocone n
  parent_occurrence := T.parent_occurrence_cocone n
  parent_decoration := T.decoration_cocone n
  material := T.material_cocone n

end TowerData

/-- The existing clean/root producer suffices for coherent certified tower closure. -/
theorem coherent_tower (clean : CleanAndRootOwnership code hcode hseed) :
    Tile.Construction.Platform.Semantics.CertifiedSteps.Tower (LineageCertificate code hcode hseed)
        (@LineageEmb code hcode hseed) := by
  intro alpha run source chain certificates embeddings finish hfinish
  let T : TowerData code hcode hseed :=
    ⟨alpha,run,source,chain,certificates,embeddings,finish,hfinish⟩
  exact ⟨T.lineageL clean,fun n => ⟨T.embeddingL clean n⟩⟩

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms TowerData.source_cocone

open Tile.Construction.Tower.Sites in
#print axioms TowerData.decoration_cocone

open Tile.Construction.Tower.Sites in
#print axioms TowerData.embeddingL

open Tile.Construction.Tower.Sites in
#print axioms coherent_tower

open Tile.Construction.Tower.Sites in
#check @coherent_tower



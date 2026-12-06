-- Prove2me | Definitions.hex_2a.hex_87.Def_Tile_Construction_Tower_LimitCertificate
-- name    : Tile_Construction_Tower_LimitCertificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:57:22.195795+00:00
-- url     : https://prove2.me/theorems/2a8785a1-f460-5246-8b8b-e41812017571
-- title:
--   Tile.Construction.Tower.LimitCertificate
-- statement:
--   The lineage certificate at the tower limit.
--
--   Definition layer of module `Tile.Construction.Tower.LimitCertificate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/LimitCertificate.lean

import Definitions.hex_1f.hex_bc.Def_Tile_Simulation_CommitMacrostepCertificate
import Definitions.hex_74.hex_e6.Def_Tile_Construction_Tower_Materials

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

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

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- The fixed finite-block decoder commutes with this certified tower's union. -/
theorem limit_decode_eq :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        T.finish.1 =
      (T.run.limitState (code.system hcode)).1 := by
  rw [T.hfinish]
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      T.chain.toOmegaChain.limit =
    (T.run.toOmegaChain (code.system hcode)).limit
  rw [← Representation.representedOmega_limit]
  exact CommitMacrostepCertificate.omegaChain_limit_congr (funext fun n => (T.cs n).decode_eq)

/-- The limit is certified by the same snapshot records and actual materials. -/
def lineageL (clean : CleanAndRootOwnership code hcode hseed) :
    LineageCertificate code hcode hseed T.finish (T.run.limitState (code.system hcode)) where
  history := T.LH
  raw := T.rawL
  ancestry := T.ancL
  materials := T.materialsL
  roots := (clean T.finish T.LH T.rawL T.ancL T.materialsL).1
  decode_eq := T.limit_decode_eq
  owner_decoded y := by
    obtain ⟨tile,ht⟩ := T.dec_owner (T.NY y) (T.XY y)
    refine ⟨tile,?_⟩
    rw [← T.limit_decode_eq]
    change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        T.finish.1
      (AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y))).owner = some tile
    rw [owner_reindex]
    exact ht

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms TowerData.limit_decode_eq

open Tile.Construction.Tower.Sites in
#print axioms TowerData.lineageL

open Tile.Construction.Tower.Sites in
#check @TowerData.lineageL



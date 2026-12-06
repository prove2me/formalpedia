-- Prove2me | Definitions.hex_ea.hex_68.Def_Tile_Construction_Platform_PointwiseUniversalReduction
-- name    : Tile_Construction_Platform_PointwiseUniversalReduction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:32:36.401239+00:00
-- url     : https://prove2.me/theorems/ea68670d-2897-5f53-8d35-ce8a53cef320
-- title:
--   Tile.Construction.Platform.PointwiseUniversalReduction
-- statement:
--   The paper-stage I2 boundary for the repaired stock, prime decoder and.
--
--   Definition layer of module `Tile.Construction.Platform.PointwiseUniversalReduction` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Platform/PointwiseUniversalReduction.lean

import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

set_option autoImplicit false

namespace Tile.Construction.Platform.PointwiseUniversalReduction

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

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

/-- The paper's remaining theorem stages, over the installed S* construction.
The static finite certificate is chosen once, before every target code and
history. Later fields consume that same certificate and the fixed source
contracts; no source model, role universe, world or service interpretation
is an independent datum. -/
structure I2Open : Prop where
  /-- Stage 2 orientation, `docs/r5-m1m2-proof.md:46–59` and CP30
  `GLOBAL-ORIENTATION-PROOF.md`: full nonblank stock coverage, all-role PNI,
  native seed occupancy and ordinary HEAD predecessor zm. -/
  orientation : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate

end

end Tile.Construction.Platform.PointwiseUniversalReduction



-- Prove2me | solution 1 for Tile.Construction.Chain.ProbeRegistration.exit_mem_U5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:02:08.839815+00:00
-- url     : https://prove2.me/submissions/8deab5c5-2976-43c1-abb9-2850a224f128

import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_stock_image {j : Fin 4} {F : Tile.Construction.Family.Family String}
    {s : PhysicalTile 3 String} (hs : s ∈ F.stock) :
    tile j s ∈ (family j F).stock := by
  rw [stock_family]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Core



end

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Z10BStructural



end

-- source: Tile.Construction.Prefix.NativeSpell
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NativeSpell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

/-- The old terminal fork keys carry no glue on `−z`. -/
theorem oldFork_zm_none (j : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p Checker.TreeStock.zm =
        none := by
  fin_cases j <;> cases p <;> rfl

section Fibre

open Tile.Construction.Model.ServiceInstallLayout (incoming destination readerCell gateCell sideStep)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

end Fibre

end Tile.Construction.Prefix.NativeSpell



end

-- source: Tile.Construction.Probe.Lu
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Lu

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

noncomputable section

/-- Exact source occurrence, uniform in all semantic countdown states. -/
theorem stationTile_luIndex (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Prefix.ProbeFamily.stationTile (luIndex p s b) =
      Tile.Construction.Prefix.ProbeReader.rawTile p s b .lu := by
  rfl

/-- The ordinary LU cannot trigger the source terminal-fork repair:
    its xm face is blank. -/
theorem sourceLu_terminal_false (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork (sourceLu p s b) = false := by
  rfl

/-- The actual source repair fixes this constructor. -/
theorem sourceLu_repair (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.FrameZero.Probe.repair (sourceLu p s b) = sourceLu p s b := by
  simp only [Tile.Construction.FrameZero.Probe.repair, sourceLu_terminal_false,
    Bool.false_eq_true, ite_false]

/-- The actual repaired family generator at the exhibited occurrence. -/
theorem station_gen_luIndex (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.FrameZero.Probe.stationFamily.gen (luIndex p s b) =
      sourceLu p s b := by
  change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeReader.physicalSpell
        (Tile.Construction.Prefix.ProbeFamily.stationTile (luIndex p s b))) = _
  rw [stationTile_luIndex]
  exact sourceLu_repair p s b

/-- Source-family membership uses the occurrence, not a stock scan. -/
theorem sourceLu_mem_station (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    sourceLu p s b ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock := by
  exact Tile.Construction.Family.Family.mem_stock.mpr
    ⟨luIndex p s b, station_gen_luIndex p s b⟩

/-- Vertical direction is fixed by each of the four physical frames.
    This checks frame geometry only, not states or stock. -/
theorem framed_sourceLu_zm (frame : Fin 4) (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Frames.Frozen.tile frame (sourceLu p s b) zm = some
      (Tile.Construction.Frames.Frozen.label frame
        (Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo p s 3)))) := by
  fin_cases frame <;> rfl

/-- The source-primary base really contains this repaired PROBE occurrence. -/
theorem sourceLu_mem_base (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    sourceLu p s b ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock _).2
  apply Or.inr
  apply Or.inr
  apply (Tile.Construction.FrameZero.Core.mem_core_stock _).2
  exact Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl (sourceLu_mem_station p s b)))))

/-- Framing follows the actual z10b catalog entry. -/
theorem framed_sourceLu_mem_old_stock (frame : Fin 4) (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Frames.Frozen.tile frame (sourceLu p s b) ∈
      Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  rw [Tile.Construction.Family.Inventory.mem_stock]
  refine ⟨Tile.Construction.Labels.Inventory.Fam.z10b frame, ?_⟩
  change Tile.Construction.Frames.Frozen.tile frame (sourceLu p s b) ∈
    (Tile.Construction.Frames.Frozen.family frame
        Tile.Construction.FrameZero.Z10BStructural.base).stock
  exact Tile.Construction.Frames.Frozen.mem_stock_image (sourceLu_mem_base p s b)

/-- The installed six-key deletion cannot remove an LU with nonblank zm. -/
theorem framed_sourceLu_not_delete6 (frame : Fin 4) (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Frames.Frozen.tile frame (sourceLu p s b)) := by
  rintro ⟨side, par, _, he⟩
  have hz := congrFun he zm
  rw [framed_sourceLu_zm, Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldKey,
    Tile.Construction.Prefix.NativeSpell.oldFork_zm_none] at hz
  cases hz

end

end Tile.Construction.Probe.Lu



end

-- source: Tile.Construction.Chain.ProbeRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA chainBlockers)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Chain.Render (zmD zpD)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

section NewTiles

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositPrefixForeign

/-- The framed exit LU is an installed U5 tile. -/
theorem exit_mem_U5_proof (turn : Fin 4) :
    Tile.Construction.Frames.Frozen.tile turn exitTileT ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨Tile.Construction.Probe.Lu.framed_sourceLu_mem_old_stock turn false .head false,
      Tile.Construction.Probe.Lu.framed_sourceLu_not_delete6 turn false .head false⟩)

end NewTiles

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Chain.ProbeRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Chain in
open Tile.Construction.Chain.ProbeRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA chainBlockers) in
open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT) in
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Chain.Render (zmD zpD) in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.DepositRepairStock in
open Tile.Construction.Passes.Delay.DepositPrefixForeign in
theorem solution :
    ∀ (turn : Fin 4),
    Tile.Construction.Frames.Frozen.tile turn exitTileT ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  @Tile.Construction.Chain.ProbeRegistration.exit_mem_U5_proof
end

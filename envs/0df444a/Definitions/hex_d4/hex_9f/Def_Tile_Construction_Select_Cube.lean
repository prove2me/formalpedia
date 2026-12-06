-- Prove2me | Definitions.hex_d4.hex_9f.Def_Tile_Construction_Select_Cube
-- name    : Tile_Construction_Select_Cube
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:15:40.395017+00:00
-- url     : https://prove2.me/theorems/d49fe281-b006-5067-bb8a-6424ba0ea90b
-- title:
--   Tile.Construction.Select.Cube
-- statement:
--   SELECT station and return roles lie in the receiver cube.
--
--   Definition layer of module `Tile.Construction.Select.Cube` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Cube.lean

import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Select.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube (receiverC_eq receiverM_eq receiverHeight_eq context_centre translate_centre_eq_at)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The SELECT frame: RET's C′/D′ point `cdPlace 0`, turned by `2 + side`. -/
theorem selectFrame_place (context : ReceiverContext code) (u : Position 3) :
    (context.selectFrame hcode hseed).place u =
      context.centre hcode hseed +
        (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
            (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
                receiverM code.tiles.length) + 0) -
          Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
            (Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
              (receiverHeight code.tiles.length))) +
        Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) u := by
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : ∀ p, Tile.Construction.Return.RetNativeJ.rotP 2 context.side p =
      Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) p := fun p =>
    Tile.Construction.Return.CdCoherence.rotP_tie 2 context.side (2 + context.side) htie p
  simp only
      [ReceiverContext.selectFrame, Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place,
    ReceiverContext.cdPlace, ReceiverContext.retFrame, Tile.Construction.Return.RetNativeJ.retFrame,
    Position.translate, ReceiverContext.cdWidth, ReceiverContext.retWidth,
    ReceiverContext.C, ReceiverContext.M, ReceiverContext.height, hrot]
  rfl

/-- The typed Q6 run writes one bit per read bit. -/
theorem q6Run_fst_length : ∀ (s : Tile.Construction.Prefix.State.State) (w : List Bool),
    (q6Run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by
    show ((Tile.Construction.Prefix.Transition.step s b).1 ::
      (q6Run (Tile.Construction.Prefix.Transition.step s b).2 w).1).length = _
    rw [List.length_cons, q6Run_fst_length]
    rfl

/-- The receiver's normalized SELECT word has the full delivered length `C + 2`. -/
theorem selectWord_length (context : ReceiverContext code) :
    context.selectWord.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 := by
  show (q6Run .head context.original.bits).1.length = _
  rw [q6Run_fst_length, context.word_eq, ← receiverC_eq]
  exact context.fields.full_length

end Tile.Construction.Select.Cube



end



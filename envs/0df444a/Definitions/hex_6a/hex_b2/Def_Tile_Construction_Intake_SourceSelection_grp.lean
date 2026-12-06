-- Prove2me | Definitions.hex_6a.hex_b2.Def_Tile_Construction_Intake_SourceSelection_grp
-- name    : Tile_Construction_Intake_SourceSelection_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:16:00.946371+00:00
-- url     : https://prove2.me/theorems/6ab2d8c3-a286-5479-8f30-5901dff4074a
-- title:
--   Intake.SourceSelection and 2 more modules
-- statement:
--   Definition layer of 3 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Intake.DeliveryScript`, `Tile.Construction.Intake.DeliveredContext`, `Tile.Construction.Intake.SourceSelection`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryScript.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveredContext.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/SourceSelection.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_44.hex_a6.Def_Tile_Construction_Intake_DeliveryPayload
import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Definitions.hex_bf.hex_b0.Def_Tile_Construction_Dispatch_Anchor
import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp

-- source: Tile.Construction.Intake.DeliveryScript
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.ColoredOneStep Tile.Construction.Progress.CaseNoHead

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Generic

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end Generic

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The HEAD entry of the incoming edge on side `side` of `y`. -/
def headEntry (n : ℕ) (y : Position 2) (side : Fin 4) : Position 3 × TileType 3 (GluePort String) :=
  (headSite n y side,headTile side)

/-- The colored list toward the undecoded `y` from its binding neighbour
`x = y + e`, split at the fresh HEAD (paper §§3.1–3.3, CP2 §§1–9, M3 §§7.2–7.6,
M3 receiver lift §§2–5). `pre` is the same-choice CP2 delivery, `rest` the
receiver continuation through the prime decode. -/
structure DeliveryWitness (G : (simulator code hcode hseed).State) (y : Position 2)
    (e : Direction 2) (t : TileType 2 (GluePort code.Label)) where
  pre : List (Position 3 × TileType 3 (GluePort String))
  side : Fin 4
  rest : List (Position 3 × TileType 3 (GluePort String))
  edge : (Tile.Construction.Model.ServiceInstallLayout.incoming y side).1 =
      Position.translate e.step y
  head_vacant : G.1 (headSite code.tiles.length y side) = none
  head_cube : InCube code y (headSite code.tiles.length y side)
  stock : ∀ a ∈ (pre ++ [headEntry code.tiles.length y side]) ++ rest,
    a.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock
  parent : ∀ i : Fin ((pre ++ [headEntry code.tiles.length y side]) ++ rest).length,
    Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) G.1
      ((pre ++ [headEntry code.tiles.length y side]) ++ rest) i
  compatible : Tile.Construction.Progress.FirstMissing.Compatible G.1
    ((pre ++ [headEntry code.tiles.length y side]) ++ rest)
  consistent : SiteConsistent ((pre ++ [headEntry code.tiles.length y side]) ++ rest)
  pre_cube : ∀ a ∈ pre, InCube code (Position.translate e.step y) a.1 ∨ InCube code y a.1
  rest_cube : ∀ a ∈ rest, InCube code y a.1
  decodes : ∀ X : RawAssembly 3 (GluePort String), Configuration.IsSubconfiguration G.1 X →
    (∀ a ∈ (pre ++ [headEntry code.tiles.length y side]) ++ rest, X a.1 = some a.2) →
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X y =
        some t

/-- OPEN, shared by `colored_one_step` (M3 §6) and M4 CaseNoHead (§2.1): at every
Adm₀ certificate, every undecoded `y` and every decoded face neighbour `y + e`
whose tile `u` binds the target tile `t` on `e`, the colored list exists. -/
def DeliveryScript (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (G : (simulator code hcode hseed).State) (alpha : (code.system hcode).State),
    LineageCertificate code hcode hseed G alpha →
    ∀ (y : Position 2) (e : Direction 2) (u t : TileType 2 (GluePort code.Label)),
      alpha.1 y = none → alpha.1 (Position.translate e.step y) = some u →
      t ∈ (code.system hcode).tileSet →
      0 < bondStrength (code.system hcode).glue.interactionLaw t u e →
      Nonempty (DeliveryWitness (hcode := hcode) G y e t)

end

end Tile.Construction.Intake.DeliveryScript



end

-- source: Tile.Construction.Intake.DeliveredContext
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveredContext

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Out.CarriedWord (render digVal outMarks outSide)

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.PayloadScale (r5C r5M R5Shape)

open Tile.Construction.Prefix.Source (ReceiverContext receiverC receiverM receiverProbe)

noncomputable section

theorem completedInput_ds (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)
    (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig u).ds =
        seedProbe n := by
  unfold Tile.Construction.Intake.DeliveryPayload.completedInput; rfl

/-- The same delivered input at equal size parameters; every data field is literally kept. -/
def castInput {C M C' M' : ℕ} (hC : C = C') (hM : M = M') (I : DeliveredInput C M) :
    DeliveredInput C' M' where
  d0 := I.d0
  d1 := I.d1
  mark := I.mark
  counter0 := I.counter0
  fields := I.fields
  body := I.body
  ds := I.ds
  fields_length := I.fields_length
  digits_nonempty := I.digits_nonempty
  full_length := hC ▸ I.full_length
  probe_length := hM ▸ I.probe_length

theorem castInput_word {C M C' M' : ℕ} (hC : C = C') (hM : M = M') (I : DeliveredInput C M) :
    (castInput hC hM I).word = I.word := rfl

section CastFields

variable {C M C' M' : ℕ} (hC : C = C') (hM : M = M') (I : DeliveredInput C M)

theorem castInput_ds : (castInput hC hM I).ds = I.ds := rfl

end CastFields

theorem receiverC_eq (n : ℕ) : receiverC n = r5C n := by unfold receiverC; rfl

theorem receiverM_eq (n : ℕ) : receiverM n = r5M n := by unfold receiverM; rfl

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

/-- The completed input at the receiver's size parameters. -/
def deliveredInput (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    DeliveredInput (receiverC code.tiles.length) (receiverM code.tiles.length) :=
  castInput (receiverC_eq code.tiles.length).symm (receiverM_eq code.tiles.length).symm
    (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode code.tiles.length rfl w dig
        u)

theorem deliveredInput_eq (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    deliveredInput hcode w dig u =
      castInput (receiverC_eq code.tiles.length).symm (receiverM_eq code.tiles.length).symm
        (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode code.tiles.length rfl w
            dig u) := by
  unfold deliveredInput; rfl

theorem deliveredInput_word (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    (deliveredInput hcode w dig u).word =
      Tile.Construction.Intake.DeliverySource.completedWord code hcode code.tiles.length w dig
          u := by
  rw [deliveredInput_eq, castInput_word]
  have h := Tile.Construction.Intake.DeliveryPayload.completedPayload_val code hcode
      code.tiles.length rfl w dig u
  unfold Tile.Construction.Intake.DeliveryPayload.completedPayload
      Tile.Construction.Model.ServiceInstallLayout.Payload.ofInput at h
  exact h

theorem deliveredInput_ds (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    (deliveredInput hcode w dig u).ds = receiverProbe code.tiles.length := by
  rw [deliveredInput_eq, Tile.Construction.Intake.ReceiverCube.receiverProbe_eq, castInput_ds]
  exact completedInput_ds code hcode code.tiles.length rfl w dig u

variable (y : Position 2) (side : Fin 4) (gate head :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
  (job version : ℕ) (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label))

end

end Tile.Construction.Intake.DeliveredContext



end

-- source: Tile.Construction.Intake.SourceSelection
section

set_option autoImplicit false

namespace Tile.Construction.Intake.SourceSelection

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **`SourceSelection cert x u`** (transport proof §2.4): the actual TAKE of `x`, its receiver
context and pristine input row, the live ALIGN exit extending it, and the anchored canonical
dispatch root whose chosen record is the decoded value `u`. -/
structure SourceSelection {G : (simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) (x : Position 2)
    (u : TileType 2 (GluePort code.Label)) where
  take : cert.history.NonseedOccurrence
  role : SelectStationRole
  choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef
  take_reg : (cert.ancestry.registration take).source = .selectStation role choice
  is_take : role.IsTake
  even : role.odd = false
  context : ReceiverContext code
  word_eq : role.word = context.selectWord
  side_eq : role.side = context.selectSide
  frame_eq : role.frame = context.selectFrame hcode hseed
  receiver_eq : context.receiver = x
  dig : Bool × Bool
  p : ℕ
  s : Fin 4
  hp : 1 ≤ p ∧ p ≤ code.tiles.length
  input : role.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
    (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
        (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s
  exit : CbpExit role.word role.side role.odd 3
  exit_key : exit.key = .align
  exit_prefix : role.trace.writtenPrefix ++ [role.trace.row.bp] <+: exit.output
  root : Root
  root_word : root.word.bits = exit.output
  root_sender : root.word.sender = x
  root_side : root.side = role.side
  root_parity : root.parity = role.odd
  root_frame : root.frame = role.frame
  anchored : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed root
  canonical : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root
  live : root.live = (p, s)
  chosen_lt : root.chosen.val < code.tiles.length
  value : ∃ h : 1 ≤ root.chosen.val + 1 ∧ root.chosen.val + 1 ≤ code.tiles.length,
    u = Tile.Construction.Select.CarriedWordSelection.recTile code (root.chosen.val + 1) h

end

end Tile.Construction.Intake.SourceSelection



end



-- Prove2me | Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
-- name    : Tile_Construction_Select_SeamLifts
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:02:32.169076+00:00
-- url     : https://prove2.me/theorems/156bb1f4-0e6a-5186-9a9a-9229bb23cc81
-- title:
--   Tile.Construction.Select.SeamLifts
-- statement:
--   Seam lifts for `SourceRegistration`: the binding assembly at the four seams and the seed.
--
--   Definition layer of module `Tile.Construction.Select.SeamLifts` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Intake_DeliveredContext_deliveredInput_shape`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/SeamLifts.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d8.hex_76.Def_Tile_Construction_Tower_OwnerStable_grp
import Theorems.hex_1d.hex_53.Thm_Tile_Construction_Intake_DeliveredContext_deliveredInput_shape

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

abbrev OutOccurrence := Tile.Construction.Passes.Out.OutgoingSource.Occurrence

abbrev DispatchOccurrence := Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence

abbrev Root := Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Exactly the required current-occurrence conclusion of `SourceRegistration`. -/
def Admitted (raw : RawSkeleton history) (c : history.NonseedOccurrence)
    (prev : Prior history c) : Prop :=
  ∃ reg : AuthRegistration history c,
    EdgeData (raw := raw) prev reg ∧
    ∀ d : DispatchOccurrence, reg.source = .dispatch d →
      SelectedRootBindingPrior prev d.source.root

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

/-- Parse the completed bits while retaining the actual handed `WordVersion`. -/
def contextOnWord (b : Position 2) (exit : Fin 4)
    (word : WordVersion) (gate head : EntryRef)
    (winner : Fin 4) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label))
    (sender : word.sender = b)
    (bits : word.bits =
      Tile.Construction.Intake.DeliverySource.completedWord code hcode code.tiles.length winner dig
          u) :
    ReceiverContext code :=
  { receiver := Tile.Construction.Model.ServiceInstallLayout.destination (b, exit)
    side := Tile.Construction.Model.ServiceInstallLayout.opp exit
    original := word
    gate := gate
    head := head
    fields := Tile.Construction.Intake.DeliveredContext.deliveredInput hcode winner dig u
    word_eq := bits.trans
      (Tile.Construction.Intake.DeliveredContext.deliveredInput_word hcode winner dig u).symm
    sender_eq := by
      have h : Tile.Construction.Model.ServiceInstallLayout.incoming
          (Tile.Construction.Model.ServiceInstallLayout.destination (b, exit))
          (Tile.Construction.Model.ServiceInstallLayout.opp exit) = (b, exit) :=
        Tile.Construction.Model.ServiceInstallLayout.incoming_destination (b, exit)
      change word.sender = (Tile.Construction.Model.ServiceInstallLayout.incoming
        (Tile.Construction.Model.ServiceInstallLayout.destination (b, exit))
            (Tile.Construction.Model.ServiceInstallLayout.opp exit)).1
      rw [h]
      exact sender
    shape := Tile.Construction.Intake.DeliveredContext.deliveredInput_shape hcode winner dig u
    probe_eq := Tile.Construction.Intake.DeliveredContext.deliveredInput_ds hcode winner dig u }

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

theorem seedInput_shape (n r : Nat) (d : Fin 4) (hn : code.tiles.length = n) :
    Tile.Construction.Model.PayloadScale.R5Shape n
      (Tile.Construction.Seed.Input.seedInput code hcode n r d hn).counter0
      (Tile.Construction.Seed.Input.seedInput code hcode n r d hn).fields
      (Tile.Construction.Seed.Input.seedInput code hcode n r d hn).body
      (Tile.Construction.Seed.Input.seedInput code hcode n r d hn).ds := by
  let I := Tile.Construction.Seed.Input.seedInput code hcode n r d hn
  have hc0 : I.counter0.length = (Tile.Construction.Model.Scale.widths n).1 := by
    change (Tile.Construction.Seed.Input.seedC0 n).length = _
    apply Tile.Construction.Passes.Cbp.RawOffered.seedCB_width n
    have h := Tile.Construction.Seed.Input.seedCB_cons n
    rw [h]
    exact List.mem_cons_self
  have hfw : ∀ f ∈ I.fields, f.2.length = (Tile.Construction.Model.Scale.widths n).1 := by
    intro f hf
    change f ∈ (seedCB n).tail.map (fun x => (false, x)) at hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact Tile.Construction.Passes.Cbp.RawOffered.seedCB_width n (List.mem_of_mem_tail hx)
  have hds : I.ds.length = (Tile.Construction.Model.Scale.widths n).2 := by
    change (seedProbe n).length = _
    rw [Tile.Construction.Seed.MacroSeedWord.seedProbe,
        Tile.Construction.Model.Params.paddedBitsLE_length]
  have hfc := I.fields_length
  have hfull := I.full_length
  rw [Tile.Construction.Model.PayloadScale.deliveredWord_length _ _ _ _ _ _ _ _ hfw,
    hc0, hfc, hds, Tile.Construction.Model.PayloadScale.r5C_add_two] at hfull
  unfold Tile.Construction.Model.Scale.wordLengthR5 Tile.Construction.Model.Scale.wordLength
      at hfull
  change Tile.Construction.Model.PayloadScale.R5Shape n I.counter0 I.fields I.body I.ds
  refine ⟨hc0, hfc, hfw, ?_, hds⟩
  omega

end SeedShape

end

end Tile.Construction.Select.SeamLifts



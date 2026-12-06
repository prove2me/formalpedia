-- Prove2me | solution 1 for Tile.Construction.Intake.DeliveredContext.deliveredInput_shape
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:26:04.681025+00:00
-- url     : https://prove2.me/submissions/abeedd20-b300-488f-bdba-f0819d35de7a

import Definitions.hex_6a.hex_b2.Def_Tile_Construction_Intake_SourceSelection_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Seed.Input
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Input

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Tile3 Edge)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming)

open Tile.Construction.Select.Payload (Encodes rowWord)

open Tile.Construction.Select.Select (Framed)

theorem seed_framed (n : ℕ) :
    Framed (codeContent code hcode (false, false) (seedCB n) (seedProbe n)) := by
  have hw := widths_pos n
  refine ⟨by simp [codeContent, seedCB, seedCounters_length], ?_, ?_⟩
  · intro x hx
    simp only [codeContent, seedCB, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  · intro h
    have h' := congrArg List.length h
    simp [codeContent, seedProbe] at h'
    omega

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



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

/-- The data fields of the completed input, by unfolding only `completedInput`. -/
theorem completedInput_counter0 (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)
    (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig u).counter0 =
      (Tile.Construction.Intake.DeliveryPayload.completedContent code hcode n dig).cb.headD [] := by
  unfold Tile.Construction.Intake.DeliveryPayload.completedInput; rfl

theorem completedInput_fields (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)
    (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig u).fields =
      (Tile.Construction.Intake.DeliveryPayload.completedContent code hcode n dig).cb.tail.map
          fun x => (false, x) := by
  unfold Tile.Construction.Intake.DeliveryPayload.completedInput; rfl

/-- **Delivered shape.** The completed TDN.12 input has the R5 shape at target size `n`: a first
counter and fourteen further counters of the native width, the body of `4n² + 5n + 1` symbols and
the native probe. The body count is read off the proved full length. -/
theorem completedInput_shape (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)
    (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    R5Shape n (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig
        u).counter0
      (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig u).fields
      (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig u).body
      (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig u).ds := by
  -- the counters of the completed content
  have hcb : ∀ x ∈ (Tile.Construction.Intake.DeliveryPayload.completedContent code hcode n dig).cb,
      x.length = (Tile.Construction.Model.Scale.widths n).1 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Tile.Construction.Passes.Cbp.RawOffered.spend_len hx
    exact hxy.trans (Tile.Construction.Passes.Cbp.RawOffered.seedCB_width n hy)
  have hlen : (Tile.Construction.Intake.DeliveryPayload.completedContent code hcode n
      dig).cb.length = 15 := by
    simp only [Tile.Construction.Intake.DeliveryPayload.completedContent,
        Tile.Construction.Chain.Word.spentContent, codeContent,
      Tile.Construction.Chain.Word.length_spend]
    exact (Tile.Construction.Seed.Input.seed_framed code hcode n).1
  have hc0 : (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig
      u).counter0.length =
      (Tile.Construction.Model.Scale.widths n).1 := by
    rw [completedInput_counter0]
    cases hc : (Tile.Construction.Intake.DeliveryPayload.completedContent code hcode n dig).cb with
    | nil => rw [hc] at hlen; simp at hlen
    | cons x xs =>
      exact hcb x (by rw [hc]; exact List.mem_cons_self)
  have hfw : ∀ f ∈ (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig
      u).fields,
      f.2.length = (Tile.Construction.Model.Scale.widths n).1 := by
    intro f hf
    rw [completedInput_fields] at hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact hcb x (List.mem_of_mem_tail hx)
  have hds : (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig
      u).ds.length =
      (Tile.Construction.Model.Scale.widths n).2 := by
    rw [completedInput_ds, seedProbe, Tile.Construction.Model.Params.paddedBitsLE_length]
  have hfc := (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig
      u).fields_length
  have hfull := (Tile.Construction.Intake.DeliveryPayload.completedInput code hcode n hn w dig
      u).full_length
  rw [Tile.Construction.Model.PayloadScale.deliveredWord_length _ _ _ _ _ _ _ _ hfw, hc0, hfc, hds,
    Tile.Construction.Model.PayloadScale.r5C_add_two] at hfull
  unfold Tile.Construction.Model.Scale.wordLengthR5 Tile.Construction.Model.Scale.wordLength
      at hfull
  refine ⟨hc0, hfc, hfw, ?_, hds⟩
  omega

section CastFields

variable {C M C' M' : ℕ} (hC : C = C') (hM : M = M') (I : DeliveredInput C M)

theorem castInput_counter0 : (castInput hC hM I).counter0 = I.counter0 := rfl

theorem castInput_fields : (castInput hC hM I).fields = I.fields := rfl

theorem castInput_body : (castInput hC hM I).body = I.body := rfl

end CastFields

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

theorem deliveredInput_shape_proof (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    R5Shape code.tiles.length (deliveredInput hcode w dig u).counter0
      (deliveredInput hcode w dig u).fields (deliveredInput hcode w dig u).body
      (deliveredInput hcode w dig u).ds := by
  rw [deliveredInput_eq, castInput_counter0, castInput_fields, castInput_body, castInput_ds]
  exact completedInput_shape code hcode code.tiles.length rfl w dig u

variable (y : Position 2) (side : Fin 4) (gate head :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
  (job version : ℕ) (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label))

end

end Tile.Construction.Intake.DeliveredContext



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.DeliveredContext in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.ATAM.R5Service (Side) in
open Tile.Construction.Passes.Out.CarriedWord (render digVal outMarks outSide) in
open Tile.Construction.Select.CarriedWordSelection (codeContent) in
open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe) in
open Tile.Construction.Select.SiteIndex (bits) in
open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput) in
open Tile.Construction.Model.PayloadScale (r5C r5M R5Shape) in
open Tile.Construction.Prefix.Source (ReceiverContext receiverC receiverM receiverProbe) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} (hcode : code.Valid) (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)),
    R5Shape code.tiles.length (deliveredInput hcode w dig u).counter0
      (deliveredInput hcode w dig u).fields (deliveredInput hcode w dig u).body
      (deliveredInput hcode w dig u).ds :=
  @Tile.Construction.Intake.DeliveredContext.deliveredInput_shape_proof
end

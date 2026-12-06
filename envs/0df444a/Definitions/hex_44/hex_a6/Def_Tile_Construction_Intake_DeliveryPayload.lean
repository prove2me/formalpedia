-- Prove2me | Definitions.hex_44.hex_a6.Def_Tile_Construction_Intake_DeliveryPayload
-- name    : Tile_Construction_Intake_DeliveryPayload
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:42:57.498564+00:00
-- url     : https://prove2.me/theorems/44a6bc8b-01fc-5b61-808c-94ddde712b14
-- title:
--   Tile.Construction.Intake.DeliveryPayload
-- statement:
--   Typed payloads for normalized completed chain artifacts.
--
--   Definition layer of module `Tile.Construction.Intake.DeliveryPayload` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryPayload.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a6.hex_67.Def_Tile_Construction_Intake_MigratedCore_grp
import Definitions.hex_e7.hex_8f.Def_Tile_Construction_Seed_Seed_grp
import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPayload

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.Input (toBody BodyOK bits_body recsFrom_body bits_cnts bits_cbSyms_none)

/-- Clear counter marks permit the delivered-word decomposition with arbitrary D bits. -/
theorem bits_render_eq_digits (c : Content) (mk : Marks) (hs : mk.sstar = none)
    (hb : mk.bstar = none) (hd : mk.bdag = none)
    {c₀ : List (Bool × Bool)} {cs : List (List (Bool × Bool))} (hcb : c.cb = c₀ :: cs) :
    true :: bits (render c mk) =
      deliveredWord c.dig.1 c.dig.2 false c₀ (cs.map fun x => (false, x))
        ((Sym.B false false :: recsFrom c mk 1 c.n).map toBody) c.probe := by
  have hbody : bits (Sym.B false false :: recsFrom c mk 1 c.n) =
      bodyBits ((Sym.B false false :: recsFrom c mk 1 c.n).map toBody) := by
    apply bits_body
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [BodyOK, encF, enc, toBody, bodySymbolBits]
    · exact recsFrom_body c mk 1 c.n x hx
  have hP : bits (c.probe.map Sym.P) = probeBits c.probe := by
    induction c.probe with
    | nil => rfl
    | cons b l ih => rw [List.map_cons, bits_cons, ih]; simp [probeBits, encF, bitSym]
  have hcbits : bits (cbSyms none 0 c.cb) =
      sepSym false ++ pairsIn c₀ ++ fieldsIn (cs.map fun x => (false, x)) := by
    rw [hcb, cbSyms, bits_cons, bits_append, bits_cnts, bits_cbSyms_none]
    simp [encF, sepSym]
  simp only [render, preSyms, postSyms, hs, hb, hd, bits_append, bits_cons, bits_nil,
    List.cons_append, List.nil_append, hcbits, hP, deliveredWord, deliveredTail, counterBlock,
    probeTail, List.append_assoc, List.cons.injEq, true_and]
  rw [← hbody, bits_cons]
  simp [encF, enc, dirSym, sepSym, endSym]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)

/-- The completed chain's content, including its retained D bits. -/
def completedContent (dig : Bool × Bool) : Content :=
  Tile.Construction.Chain.Word.spentContent (digVal dig)
      (codeContent code hcode dig (seedCB n) (seedProbe n))

/-- OUT's actual LIVE mark, before and after spending the counters. -/
def completedMarks (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) : Marks :=
  outMarks (-w) (codeContent code hcode dig (seedCB n) (seedProbe n))
    (Tile.Construction.Model.WordCodec.tileIdx code u + 1)

theorem cb_length (dig : Bool × Bool) :
    (completedContent code hcode n dig).cb.length = 15 := by
  simp [completedContent, Tile.Construction.Chain.Word.spentContent, codeContent,
    Tile.Construction.Chain.Word.length_spend, seedCB,
        Tile.Construction.Seed.MacroSeedWord.seedCounters_length]

theorem cb_cons (dig : Bool × Bool) :
    (completedContent code hcode n dig).cb =
      (completedContent code hcode n dig).cb.headD [] ::
        (completedContent code hcode n dig).cb.tail := by
  have h := cb_length code hcode n dig
  cases hc : (completedContent code hcode n dig).cb with
  | nil => rw [hc] at h; simp at h
  | cons x xs => simp

/-- Spending counter digits and retaining arbitrary D bits preserve the full R5 length. -/
theorem completedWord_length (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    (Tile.Construction.Intake.DeliverySource.completedWord code hcode n w dig u).length =
        Tile.Construction.Model.Scale.wordLengthR5 n := by
  have hwf : (completedContent code hcode n dig).WF :=
    Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig (seedCB n)
        (seedProbe n)
  have h := Tile.Construction.Select.Fits.len_render (completedContent code hcode n dig) hwf
    (Tile.Construction.Model.Scale.widths n).1 (cb_length code hcode n dig)
    (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Tile.Construction.Passes.Cbp.RawOffered.spend_len hx
      exact hxy.trans (Tile.Construction.Passes.Cbp.RawOffered.seedCB_width n hy))
    (completedMarks code hcode n w dig u)
  have hp : (completedContent code hcode n dig).probe.length =
      (Tile.Construction.Model.Scale.widths n).2 := by
    simp [completedContent, Tile.Construction.Chain.Word.spentContent, codeContent, seedProbe]
  have hc : (completedContent code hcode n dig).n = n := by
    simp [completedContent, Tile.Construction.Chain.Word.spentContent, codeContent, hn]
  rw [hp, hc] at h
  rw [Tile.Construction.Intake.DeliverySource.completedWord_eq]
  change (true :: bits (render (completedContent code hcode n dig)
    (completedMarks code hcode n w dig u))).length = _
  simp only [List.length_cons]
  rw [Tile.Construction.Model.Scale.wordLengthR5]
  omega

/-- The normalized completed word has the exact delivered-word grammar. -/
theorem completedWord_eq_delivered (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    let c := completedContent code hcode n dig
    let mk := completedMarks code hcode n w dig u
    Tile.Construction.Intake.DeliverySource.completedWord code hcode n w dig u =
      deliveredWord dig.1 dig.2 false (c.cb.headD []) (c.cb.tail.map fun x => (false, x))
        ((Sym.B false false :: recsFrom c mk 1 c.n).map toBody) (seedProbe n) := by
  dsimp only
  rw [Tile.Construction.Intake.DeliverySource.completedWord_eq]
  exact bits_render_eq_digits (completedContent code hcode n dig)
    (completedMarks code hcode n w dig u) rfl rfl rfl (cb_cons code hcode n dig)

/-- Concrete delivered input for the completed artifact, with both length couplings proved. -/
def completedInput (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) : DeliveredInput (r5C n) (r5M n) where
  d0 := dig.1
  d1 := dig.2
  mark := false
  counter0 := (completedContent code hcode n dig).cb.headD []
  fields := (completedContent code hcode n dig).cb.tail.map fun x => (false, x)
  body := (Sym.B false false :: recsFrom (completedContent code hcode n dig)
    (completedMarks code hcode n w dig u) 1
    (completedContent code hcode n dig).n).map toBody
  ds := seedProbe n
  fields_length := by simp [cb_length]
  digits_nonempty := (Tile.Construction.Seed.Input.seedInput code hcode n 1 0 hn).digits_nonempty
  full_length := by
    rw [← completedWord_eq_delivered, completedWord_length code hcode n hn, r5C_add_two]
  probe_length := (Tile.Construction.Seed.Input.seedInput code hcode n 1 0 hn).probe_length

/-- The actual normalized completed artifact as a model payload. -/
def completedPayload (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) : Payload (r5C n) (r5M n) :=
  Payload.ofInput (completedInput code hcode n hn w dig u)

/-- The constructed payload retains the exact physical word, not its canonical replacement. -/
theorem completedPayload_val (hn : code.tiles.length = n) (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    (completedPayload code hcode n hn w dig u).1 =
      Tile.Construction.Intake.DeliverySource.completedWord code hcode n w dig u := by
  unfold completedPayload Payload.ofInput
  change (completedInput code hcode n hn w dig u).word = _
  unfold DeliveredInput.word
  dsimp only [completedInput]
  exact (completedWord_eq_delivered code hcode n w dig u).symm

end Tile.Construction.Intake.DeliveryPayload



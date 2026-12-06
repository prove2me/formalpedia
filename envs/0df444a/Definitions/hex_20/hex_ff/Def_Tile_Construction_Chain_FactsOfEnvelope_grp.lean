-- Prove2me | Definitions.hex_20.hex_ff.Def_Tile_Construction_Chain_FactsOfEnvelope_grp
-- name    : Tile_Construction_Chain_FactsOfEnvelope_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:44:46.943695+00:00
-- url     : https://prove2.me/theorems/20ffd636-a87e-5a00-9865-8347e652b603
-- title:
--   Chain.FactsOfEnvelope and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Chain.ProbeRegistration`, `Tile.Construction.Chain.FactsOfEnvelope`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Chain_ProbeRegistration_exit_mem_U5`, `Tile_Construction_Passes_Out_OutgoingEnvelope_o_step`, `Tile_Construction_Passes_Out_OutgoingEnvelope_o_envelope`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/ProbeRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/FactsOfEnvelope.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Theorems.hex_06.hex_19.Thm_Tile_Construction_Chain_ProbeRegistration_exit_mem_U5
import Theorems.hex_5b.hex_05.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_o_step
import Definitions.hex_57.hex_ec.Def_Tile_Construction_Transport_SenderPrime
import Theorems.hex_a8.hex_6c.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_o_envelope

-- source: Tile.Construction.Chain.ProbeRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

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

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

/-- The PROBE launch label. -/
abbrev launchLabel : Tile.Construction.Prefix.ProbeReader.Label := .north (.lo false .head 3)

end NewTiles

/-- A system on the installed stock with the unit-strength R5 glue. -/
def platSystem : System 3 String where
  glue := Tile.Construction.Platform.TileNumbering.glue
  tileSet := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock
  seed := System.SingletonRoot.raw 0 (Tile.Construction.Frames.Frozen.tile 0 exitTileT)
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = 0
    · subst p
      rw [System.SingletonRoot.raw_root] at ht
      exact Option.some.inj ht ▸ exit_mem_U5 0
    · rw [System.SingletonRoot.raw_of_ne _ hp] at ht
      cases ht
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Chain.ProbeRegistration



end

-- source: Tile.Construction.Chain.FactsOfEnvelope
section

set_option autoImplicit false

namespace Tile.Construction.Chain.FactsOfEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Transport.SenderPrime Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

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

/-- `Lift1Output` from `Tile.Construction.Passes.Lift.Word.lift1_word`. -/
theorem lift1Output : Lift1Output := by
  intro c mk hc hs hdig
  have hk : c.dig ≠ (true, false) := by
    intro h
    rw [h] at hdig
    simp [digVal] at hdig
  have hcb : sTarget (digVal c.dig) < c.cb.length := by
    rw [hc.1]
    rcases hdig with h | h | h <;> rw [h] <;> decide
  exact (Tile.Construction.Passes.Lift.Word.lift1_word c mk hs hk hcb).1

/-- `Lift1Key` from `Tile.Construction.Passes.Lift.Word.lift1_routeKey`. -/
theorem lift1Key : Lift1Key := by
  intro c mk hc hs hdig
  have hk : c.dig ≠ (true, false) := by
    intro h
    rw [h] at hdig
    simp [digVal] at hdig
  have hcb : sTarget (digVal c.dig) < c.cb.length := by
    rw [hc.1]
    rcases hdig with h | h | h <;> rw [h] <;> decide
  exact Tile.Construction.Passes.Lift.Word.lift1_routeKey c mk hs hk hcb

/-- Spending respects rendered equality. -/
theorem renderedEq_spent {c c' : Content} (h : Tile.Construction.Transport.RenderFields.RenderedEq c
    c') (k : ℕ) :
    Tile.Construction.Transport.RenderFields.RenderedEq
        (Tile.Construction.Chain.Word.spentContent k c) (Tile.Construction.Chain.Word.spentContent k
        c') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, by simp [Tile.Construction.Chain.Word.spentContent, h3], h4, h5⟩

/-- The chain content `cK ρ bay` of a canonical root renders like the pristine content with the
bay's chain digits. -/
theorem renderedEq_cK {ρ : Root} (hC : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ)
    (bay : Fin 3) :
    Tile.Construction.Transport.RenderFields.RenderedEq (cK ρ bay)
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode (chainDigits bay)
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) := by
  obtain ⟨dig, h1, -, h3, h4, h5⟩ := hC
  exact ⟨h1, rfl, h3, h4, h5⟩

/-- **The word handed to Q6 by TDN.12 of the chain of bay `bay`** is the spent `outMarks` word of
the pristine content with the chain digits, at the root's record `chosen + 1` on the root's side. -/
theorem original_of_handoff {ρ : Root} {bay : Fin 3} {x : Occurrence} {r : ReceiverContext code}
    (hO : O_at code hcode hseed ρ bay x)
    (target : x.source.handoff x.frame = some (.q6 r.original true r.firstFrame)) :
    r.original.bits = true :: bits (render (Tile.Construction.Chain.Word.spentContent (chainId bay)
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode (chainDigits bay)
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)))
      (outMarks ρ.side (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode
          (chainDigits bay)
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (ρ.chosen.val + 1))) := by
  obtain ⟨-, hC, s, -, idx, i, -, -, -, -, hcl⟩ := hO
  obtain ⟨w, pass, p, hsrc, hbits⟩ := Tile.Construction.Invariant.ReceiverInput.handoff_q6 target
  have hctx : x.source.context = ⟨w, .tdn pass p⟩ := by rw [hsrc]; rfl
  rw [hctx] at hcl
  have hw : w.bits = wFin ρ bay := by
    cases hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx <;> rw [hseg] at hcl
    · obtain ⟨-, -, hkind, -⟩ := hcl
      simp at hkind
    · obtain ⟨-, h | h | h⟩ := hcl <;> obtain ⟨-, ⟨q, hkind⟩, -⟩ := h <;> simp at hkind
    · obtain ⟨-, -, ⟨q, hkind⟩, -⟩ := hcl
      simp at hkind
    · obtain ⟨run, hrun, -⟩ := hcl
      simp at hrun
    · obtain ⟨-, h, q, hkind, -⟩ := hcl
      simp at hkind
    · obtain ⟨-, h, q, -, hw⟩ := hcl
      exact hw
  rw [hbits, hw]
  unfold wFin
  rw [Tile.Construction.Transport.RenderFields.render_congr
      (renderedEq_spent (renderedEq_cK hC bay) (chainId bay))]
  rfl

/-- **OutExited**: the occurrence is still in the OUT family, or the chain has left OUT through an
actual `OutExit` of the bay word (`bterm` → LIFT₁ is the only handoff out of OUT). -/
def OutExited (ρ : Root) (bay : Fin 3) (x : Occurrence) : Prop :=
  (∃ (side : Fin 4) (odd : Bool), x.source.context.kind = .out side odd) ∨
  ∃ w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion, w.bits = wOut ρ bay ∧
    Nonempty (Tile.Construction.Passes.Out.OutgoingSource.OutExit w ρ.side (!ρ.fanParity))

/-- At the FAN gate the chain enters OUT. -/
theorem outExited_entry {φ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    {x : Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor φ x) (ρ : Root)
        (bay : Fin 3) :
    OutExited ρ bay x := by
  left
  have hg := h.graph
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin at hg
  split at hg
  next root live bay' word side odd column trace hb hx =>
    exact ⟨side, odd, by rw [hx]; rfl⟩
  next => exact hg.elim

/-- Every outgoing source edge keeps `OutExited`: the run context is kept, or the edge is a handoff;
the only handoff out of the OUT family is `bterm`'s, which carries its `OutExit` on the bay word. -/
theorem outExited_step {x y : Occurrence}
    (e : Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor x y)
    {ρ : Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) (hx : OutExited ρ bay x) :
    OutExited ρ bay y := by
  rcases Tile.Construction.Passes.Out.OutgoingParity.sourceGraph_local_or_handoff e.graph with
      hctx | hhand
  · rcases hx with ⟨side, odd, hk⟩ | hr
    · exact Or.inl ⟨side, odd, by rw [← hctx]; exact hk⟩
    · exact Or.inr hr
  · rcases hx with ⟨side, odd, hk⟩ | hr
    · right
      obtain ⟨-, -, s, -, idx, i, -, -, -, -, hcl⟩ := hO
      -- the OUT clause of `O` at `x`
      have hout : x.source.context.kind = .out ρ.side (!ρ.fanParity) ∧
          x.source.context.word.bits = wOut ρ bay := by
        cases hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx <;> rw [hseg] at hcl
        · obtain ⟨-, -, hkind, hbits⟩ := hcl
          exact ⟨hkind, hbits⟩
        · obtain ⟨-, h | h | h⟩ := hcl <;> obtain ⟨-, ⟨q, hkind⟩, -⟩ := h <;>
            (rw [hk] at hkind; simp at hkind)
        · obtain ⟨-, -, ⟨q, hkind⟩, -⟩ := hcl
          rw [hk] at hkind; simp at hkind
        · obtain ⟨run, hrun, -⟩ := hcl
          rw [hrun] at hk; simp at hk
        · obtain ⟨-, h, q, hkind, -⟩ := hcl
          rw [hk] at hkind; simp at hkind
        · obtain ⟨-, h, q, hkind, -⟩ := hcl
          rw [hk] at hkind; simp at hkind
      -- the OUT piece with a handoff is `bterm`
      generalize hsrc : x.source = piece at hhand hout
      cases piece with
      | bterm w side' odd' exit =>
        have hk' : side' = ρ.side ∧ odd' = !ρ.fanParity := by
          have := hout.1
          simp [SourcePiece.context] at this
          exact this
        obtain ⟨rfl, rfl⟩ := hk'
        exact ⟨w, hout.2, ⟨exit⟩⟩
      | outStation w side' odd' col hcol => simp [SourcePiece.handoff] at hhand
      | outExtra w side' odd' exit => simp [SourcePiece.handoff] at hhand
      | _ => simp [SourcePiece.context] at hout
    · exact Or.inr hr

/-- **ReceiverGeometry** (transport proof §2.4 LanePlace, §4.3 "[OL, 4 cases]"): the receiver whose
HEAD is handed by TDN.12 of the chain of bay `bay` of `ρ` has its block one `segDir (outSide ρ.side
(chainId bay))` step from the sender block, i.e. the sender block is the face neighbour of the
receiver block across the chain's exit side. -/
def ReceiverGeometry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (ρ : Root) (bay : Fin 3) (x : Occurrence) (r : ReceiverContext code),
    O_at code hcode hseed ρ bay x →
    x.source.handoff x.frame = some (.q6 r.original true r.firstFrame) →
    Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir
        (outSide ρ.side (chainId bay))).step r.receiver =
      ρ.word.sender

/-- **`ChainFacts` from the envelope `O`** and the receiver geometry of the handoff. -/
def chainFacts (hgeo : ReceiverGeometry code hcode hseed) : ChainFacts code hcode hseed where
  O ρ bay x := ∃ b : Fin 3, b.val = bay ∧ O_at code hcode hseed ρ b x ∧ OutExited ρ b x
  entry φ x h hA hC := by
    obtain ⟨b, hb⟩ := o_entry h hA hC
    exact ⟨b.val, b, rfl, hb, outExited_entry h _ b⟩
  step ρ bay x y e := by
    rintro ⟨b, hb, hO, hx⟩
    exact ⟨b, hb, o_step lift1Output lift1Key e hO, outExited_step e hO hx⟩
  owner ρ bay x := by
    rintro ⟨b, -, ⟨-, -, s, -, idx, i, -, hsend, -⟩, -⟩
    exact hsend
  envelope ρ bay x := by
    rintro ⟨b, -, hO, -⟩
    exact o_envelope ⟨ρ, b, hO⟩
  handoff ρ bay x r := by
    rintro ⟨b, -, hO, -⟩ target
    refine ⟨chainDigits b, chainId b, original_of_handoff hO target, ?_⟩
    rw [Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits]
    exact hgeo ρ b x r hO target

end

end Tile.Construction.Chain.FactsOfEnvelope



end



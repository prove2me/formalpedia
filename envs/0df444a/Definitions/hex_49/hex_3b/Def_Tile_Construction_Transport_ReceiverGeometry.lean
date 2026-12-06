-- Prove2me | Definitions.hex_49.hex_3b.Def_Tile_Construction_Transport_ReceiverGeometry
-- name    : Tile_Construction_Transport_ReceiverGeometry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:53:53.953671+00:00
-- url     : https://prove2.me/theorems/493bbeb4-9ee4-5af3-9c06-4452cf04cc9e
-- title:
--   Tile.Construction.Transport.ReceiverGeometry
-- statement:
--   TdnFrameLanding: the receiver geometry of the TDN.12 → Q6 handoff.
--
--   Definition layer of module `Tile.Construction.Transport.ReceiverGeometry` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/ReceiverGeometry.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_20.hex_ff.Def_Tile_Construction_Chain_FactsOfEnvelope_grp

set_option autoImplicit false

namespace Tile.Construction.Transport.ReceiverGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame HandoffTarget)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Out.CarriedWord (outSide)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

/-- The last leg of the chain of bay `bay` turns by the chain index `chainId bay ∈ {0, 1, 3}`. -/
theorem tdn_leg_j (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    (legAt n bay idx).j = chainId bay := by
  (open Tile.Construction.Passes Tile.Construction.Passes.Out Tile.Construction.Chain.Footprint Tile.Construction.Chain.RetentionHome Tile.Construction.Passes.Out.OutgoingFrames Tile.Construction.Travel.Word Tile.Construction.Travel.RouteOK in (
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> first | rfl | (exfalso; simp_all) | simp_all [chainId]

/-- **The exit step** (the four compass cases of §4.3): if the receiver's turn `t + 2` is the
chain turn `k + (-d)` of a root on side `d`, the face step of the chain's exit segment is the
receiver's side step. -/
theorem exit_step (d : Fin 4) (bay : Fin 3) (t : Fin 4)
    (ht : (t + 2 : Fin 4).val = (chainId bay + (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        d).val) % 4) :
    (Tile.Construction.Select.CarriedWordSelection.segDir (outSide d (chainId bay))).step =
      Tile.Construction.Model.ServiceInstallLayout.sideStep t := by
  revert ht
  fin_cases d <;> fin_cases bay <;> fin_cases t <;> decide

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- At a TDN → Q6 handoff of `O[ρ,bay]` the occurrence is on the chain's TDN leg, at its leg
frame. -/
theorem tdn_at {ρ : Root} {bay : Fin 3} {s idx i : ℕ}
    {w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {pass : Fin 12} {p : Bool} {frame : NativeFrame}
    (hcl : Clause code.tiles.length ρ bay s idx i ⟨w, .tdn pass p⟩ frame (segAt bay idx)) :
    segAt bay idx = .tdn ∧ frame = fr code.tiles.length ρ bay s idx i := by
  cases hseg : segAt bay idx <;> rw [hseg] at hcl
  · obtain ⟨-, -, hkind, -⟩ := hcl
    simp at hkind
  · obtain ⟨-, h | h | h⟩ := hcl <;> obtain ⟨-, ⟨q, hkind⟩, -⟩ := h <;> simp at hkind
  · obtain ⟨-, -, ⟨q, hkind⟩, -⟩ := hcl
    simp at hkind
  · obtain ⟨run, hrun, -⟩ := hcl
    simp at hrun
  · obtain ⟨-, h, q, hkind, -⟩ := hcl
    simp at hkind
  · exact ⟨rfl, hcl.1⟩

/-- **ReceiverGeometry** (TdnFrameLanding, §2.4/§4.3): the receiver block handed by TDN.12 of the
chain of bay `bay` of `ρ` is one `segDir (outSide ρ.side (chainId bay))` step from the sender
block. -/
theorem receiverGeometry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    Tile.Construction.Chain.FactsOfEnvelope.ReceiverGeometry code hcode hseed := by
  intro ρ bay x r hO target
  obtain ⟨-, -, s, hs, idx, i, hidx, hsend, -, -, hcl⟩ := hO
  obtain ⟨w, pass, p, hsrc, -⟩ := Tile.Construction.Invariant.ReceiverInput.handoff_q6 target
  have hctx : x.source.context = ⟨w, .tdn pass p⟩ := by rw [hsrc]; rfl
  rw [hctx] at hcl hsend
  obtain ⟨hseg, hfr⟩ := tdn_at hcl
  rw [hsrc] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp at target
  · simp only [Option.some.injEq, HandoffTarget.q6.injEq] at target
    obtain ⟨hw, -, hf⟩ := target
    have hsender : r.original.sender = ρ.word.sender := by rw [← hw]; exact hsend
    have hturn : r.side + 2 = x.frame.turn := congrArg NativeFrame.turn hf.symm
    rw [hfr] at hturn
    have hk : (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side).val = s % 4 := by
        rw [← ρ.frame_eq]; exact hs
    have ht : (r.side + 2 : Fin 4).val = (chainId bay +
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side).val) % 4 := by
      rw [hturn, hk, Nat.add_mod_mod]
      show ((legAt code.tiles.length bay idx).j + s) % 4 = _
      rw [tdn_leg_j _ bay hidx hseg]
    rw [exit_step ρ.side bay r.side ht, ← hsender, r.sender_eq]
    rfl

end Tile.Construction.Transport.ReceiverGeometry



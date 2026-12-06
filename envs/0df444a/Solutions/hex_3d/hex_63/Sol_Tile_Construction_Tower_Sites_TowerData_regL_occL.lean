-- Prove2me | solution 1 for Tile.Construction.Tower.Sites.TowerData.regL_occL
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:15:24.269809+00:00
-- url     : https://prove2.me/submissions/82f23ca2-059c-44b2-9302-7bfe56455032

import Definitions.hex_0b.hex_e4.Def_Tile_Construction_Tower_Records
import Definitions.hex_0f.hex_de.Def_Tile_Construction_Tower_PullbackAncestry

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Tower.LineageTransport
section

set_option autoImplicit false

namespace Tile.Construction.Tower.LineageTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

open Tile.Construction.Prefix.Source.SourceTransport

theorem pendingOut_iff (f : Nat → Nat)
    (a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) :
    PendingOutgoing f a b ↔
      (∃ v : OutView,
        outView a.source = some v ∧
        outView b.source = some (outViewReindex f v)) ∧
      a.choice = none ∧ b.choice = none ∧
      (a.source.moves a.frame.turn).take (a.index.val + 1) =
        (b.source.moves b.frame.turn).take (b.index.val + 1) := by
  rcases a with ⟨ar, ap, sa, fa, fca, nwa, ia, cha, cea⟩
  rcases b with ⟨br, bp, sb, fb, fcb, nwb, ib, chb, ceb⟩
  -- Eliminate non-station sources before splitting the other source.
  -- Only the station/station leaf needs tuple injectivity.
  cases sa <;> try (solve | simp only [PendingOutgoing,outView,reduceCtorEq,
    false_and,and_false,exists_false])
  all_goals cases sb <;>
    simp [PendingOutgoing, outView, outViewReindex,
      Prod.mk.injEq, eq_comm, and_assoc, and_left_comm, and_comm]

theorem pendingDisp_iff (f : Nat → Nat)
    (a b : Dispatch.Occurrence) :
    PendingDispatch f a b ↔
      (∃ v : DispView,
        dispView a.source = some v ∧
        dispView b.source = some (dispViewReindex f v)) ∧
      a.choice = none ∧ b.choice = none ∧
      a.source.moves.take (a.index.val + 1) =
        b.source.moves.take (b.index.val + 1) := by
  rcases a with ⟨ar, ap, sa, ia, cha, cea⟩
  rcases b with ⟨br, bp, sb, ib, chb, ceb⟩
  cases sa <;> cases sb <;>
    simp [PendingDispatch, dispView, dispViewReindex,
      Prod.mk.injEq, eq_comm, and_assoc, and_left_comm, and_comm]

theorem outView_piece (f : Nat → Nat)
    (p : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    outView (outgoingPiece f p) =
      (outView p).map (outViewReindex f) := by
  cases p <;> rfl

theorem dispView_piece (f : Nat → Nat) (p : Dispatch.SourcePiece) :
    dispView (dispatchPiece f p) =
      (dispView p).map (dispViewReindex f) := by
  cases p <;> rfl

theorem out_step_view (f : Nat → Nat) {a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Outgoing f a b) :
    outView b.source = (outView a.source).map (outViewReindex f) := by
  rcases h with ⟨_, _, _, _, hs | hp⟩
  · exact (by simpa [hs.1] using outView_piece f a.source)
  · rcases (pendingOut_iff f a b).mp hp with
      ⟨⟨v, ha, hb⟩, _, _, _⟩
    simp [ha, hb]

theorem out_step_choice (f : Nat → Nat)
    {a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Outgoing f a b) :
    b.choice = a.choice.map (EntryRef.reindex f) := by
  rcases h with ⟨_, _, _, _, hs | hp⟩
  · exact hs.2
  · rcases (pendingOut_iff f a b).mp hp with
      ⟨_, ha, hb, _⟩
    simp [ha, hb]

theorem disp_step_view (f : Nat → Nat)
    {a b : Dispatch.Occurrence} (h : Dispatching f a b) :
    dispView b.source = (dispView a.source).map (dispViewReindex f) := by
  rcases h with ⟨_, _, _, hs | hp⟩
  · simpa [hs.1] using dispView_piece f a.source
  · rcases (pendingDisp_iff f a b).mp hp with
      ⟨⟨v, ha, hb⟩, _, _, _⟩
    simp [ha, hb]

theorem disp_step_choice (f : Nat → Nat)
    {a b : Dispatch.Occurrence} (h : Dispatching f a b) :
    b.choice = a.choice.map (EntryRef.reindex f) := by
  rcases h with ⟨_, _, _, hs | hp⟩
  · exact hs.2
  · rcases (pendingDisp_iff f a b).mp hp with ⟨_, ha, hb, _⟩
    simp [ha, hb]

section RecordTransport

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancestryA : AuthenticatedAncestry rawA} {ancestryB : AuthenticatedAncestry rawB}
  {ancestryC : AuthenticatedAncestry rawC}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}

end RecordTransport

end

end Tile.Construction.Tower.LineageTransport



end

-- source: Tile.Construction.Tower.Rigid
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.PullbackAncestry Tile.Construction.Tower.LineageTransport

open Classical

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

theorem isOutStation_of_view {p : SourcePiece} (h : (outView p).isSome = true) :
    IsOutStation p := by
  cases p <;> first | trivial | (simp [outView] at h)

theorem isCbpStation_of_view {p : Dispatch.SourcePiece} (h : (dispView p).isSome = true) :
    IsCbpStation p := by
  cases p <;> first | trivial | (simp [dispView] at h)

theorem view_of_isOutStation {p : SourcePiece} (h : IsOutStation p) : (outView p).isSome =
    true := by
  cases p <;> first | rfl | exact h.elim

theorem view_of_isCbpStation {p : Dispatch.SourcePiece} (h : IsCbpStation p) :
    (dispView p).isSome = true := by
  cases p <;> first | rfl | exact h.elim

theorem pendingOutgoing_unbound {f : ℕ → ℕ} {r r' : Occurrence}
    (h : SourceTransport.PendingOutgoing f r r') :
    (r.choice = none ∧ IsOutStation r.source) ∧ (r'.choice = none ∧ IsOutStation r'.source) := by
  obtain ⟨⟨v,ha,hb⟩,hc,hc',-⟩ := (pendingOut_iff f r r').mp h
  exact ⟨⟨hc,isOutStation_of_view (by rw [ha]; rfl)⟩,⟨hc',isOutStation_of_view (by rw [hb]; rfl)⟩⟩

theorem pendingDispatch_unbound {f : ℕ → ℕ} {r r' : Dispatch.Occurrence}
    (h : SourceTransport.PendingDispatch f r r') :
    (r.choice = none ∧ IsCbpStation r.source) ∧ (r'.choice = none ∧ IsCbpStation r'.source) := by
  obtain ⟨⟨v,ha,hb⟩,hc,hc',-⟩ := (pendingDisp_iff f r r').mp h
  exact ⟨⟨hc,isCbpStation_of_view (by rw [ha]; rfl)⟩,⟨hc',isCbpStation_of_view (by rw [hb]; rfl)⟩⟩

theorem selectStationRole_ext {r s : SelectStationRole} (hw : r.word = s.word)
    (hs : r.side = s.side)
    (ho : r.odd = s.odd) (hf : r.frame = s.frame) (hc : r.column.val = s.column.val)
    (hsl : r.slot.val = s.slot.val) (hst : r.trace.state = s.trace.state)
    (hwp : r.trace.writtenPrefix = s.trace.writtenPrefix) (hrow : r.trace.row = s.trace.row) :
    r = s := by
  rcases r with ⟨w,sd,od,c,⟨wp,st,path,row,rm,se,re⟩,sl,fr,fe⟩
  rcases s with ⟨w',sd',od',c',⟨wp',st',path',row',rm',se',re'⟩,sl',fr',fe'⟩
  simp only at hw hs ho hf hc hsl hst hwp hrow
  subst hw hs ho hf hst hwp hrow
  have e : c = c' := Fin.ext hc
  subst e
  have e2 : sl = sl' := Fin.ext hsl
  subst e2
  rfl

theorem selectReturnRole_ext {r s : SelectReturnRole} (hw : r.word = s.word) (hs : r.side = s.side)
    (ho : r.odd = s.odd) (hf : r.frame = s.frame) (he : r.extra = s.extra)
    (hi : r.index.val = s.index.val) (hc : r.exit.column.val = s.exit.column.val)
    (hk : r.exit.key = s.exit.key) (hst : r.exit.trace.state = s.exit.trace.state)
    (hwp : r.exit.trace.writtenPrefix = s.exit.trace.writtenPrefix)
    (hrow : r.exit.trace.row = s.exit.trace.row) : r = s := by
  rcases r with ⟨w,sd,od,fr,fe,⟨c,fin,⟨wp,st,path,row,rm,se,re⟩,key,live⟩,ex,idx⟩
  rcases s with ⟨w',sd',od',fr',fe',⟨c',fin',⟨wp',st',path',row',rm',se',re'⟩,key',live'⟩,ex',idx'⟩
  simp only at hw hs ho hf he hi hc hk hst hwp hrow
  subst hw hs ho hf he hk hst hwp hrow
  have e : c = c' := Fin.ext hc
  subst e
  have e2 : idx = idx' := Fin.ext hi
  subst e2
  rfl

theorem receiverIndex_inj {context : ReceiverContext code} {r s : ReceiverRole hcode hseed context}
    (h : SourceTransport.receiverIndex r = SourceTransport.receiverIndex s) : r = s := by
  cases r <;> cases s <;> simp only [SourceTransport.receiverIndex,Prod.mk.injEq] at h
  all_goals first
    | rfl
    | (obtain ⟨-,h1,h2⟩ := h
       have e := Fin.ext h1
       subst e
       rw [Fin.ext h2])
    | (obtain ⟨-,-,h2⟩ := h
       rw [Fin.ext h2])
    | (simp at h)

theorem strict {f : ℕ → ℕ} {a b : AuthSource code hcode hseed} (hu : ¬ Unbound a)
    (h : SourceTransport.Source f a b) : b = AuthSource.reindex f a := by
  cases a with
  | receiver c r =>
    cases b with
    | receiver c' r' =>
      obtain ⟨hc,hi⟩ := h
      subst hc
      exact congrArg _ (receiverIndex_inj (hi.trans (ReceiverRole.reindex_index f c r).symm))
    | _ => exact h.elim
  | selectStation role choice =>
    cases b with
    | selectStation role' choice' =>
      obtain ⟨hw,hs,ho,hf,hc,hsl,hst,hwp,hrest⟩ := h
      cases choice with
      | none => exact (hu rfl).elim
      | some ref =>
        obtain ⟨hnc,hrow⟩ := hrest
        subst hnc
        change _ = AuthSource.selectStation (SelectStationRole.reindex f role)
            (some (ref.reindex f))
        rw [selectStationRole_ext (r := role') (s := SelectStationRole.reindex f role)
          hw hs ho hf hc hsl hst hwp hrow]
    | _ => exact h.elim
  | selectReturn role choice =>
    cases b with
    | selectReturn role' choice' =>
      obtain ⟨⟨hw,hs,ho,hf,he,hi,hc,hk,hst,hwp,hrow⟩,hch⟩ := h
      subst hch
      change _ = AuthSource.selectReturn (SelectReturnRole.reindex f role) (choice.reindex f)
      rw [selectReturnRole_ext (r := role') (s := SelectReturnRole.reindex f role)
        hw hs ho hf he hi hc hk hst hwp hrow]
    | _ => exact h.elim
  | dispatch r =>
    cases b with
    | dispatch r' =>
      obtain ⟨href,hpar,hidx,hst | hp⟩ := h
      · exact congrArg AuthSource.dispatch (dispatchOccurrence_ext href hpar hst.1 hidx hst.2)
      · exact (hu (pendingDispatch_unbound hp).1).elim
    | _ => exact h.elim
  | outgoing r =>
    cases b with
    | outgoing r' =>
      obtain ⟨href,hpar,hfr,hidx,hst | hp⟩ := h
      · exact congrArg AuthSource.outgoing (outgoingOccurrence_ext href hpar hst.1 hfr hidx hst.2)
      · exact (hu (pendingOutgoing_unbound hp).1).elim
    | _ => exact h.elim

theorem unbound_forward {f : ℕ → ℕ} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) (hu : Unbound a) : Unbound b := by
  cases a with
  | outgoing r =>
    cases b with
    | outgoing r' =>
      have hv := out_step_view f h
      have hc := out_step_choice f h
      refine ⟨by rw [hc,hu.1]; rfl,isOutStation_of_view ?_⟩
      rw [hv]
      have := view_of_isOutStation hu.2
      cases hw : outView r.source with
      | none => rw [hw] at this; cases this
      | some v => rfl
    | _ => exact h.elim
  | dispatch r =>
    cases b with
    | dispatch r' =>
      have hv := disp_step_view f h
      have hc := disp_step_choice f h
      refine ⟨by rw [hc,hu.1]; rfl,isCbpStation_of_view ?_⟩
      rw [hv]
      have := view_of_isCbpStation hu.2
      cases hw : dispView r.source with
      | none => rw [hw] at this; cases this
      | some v => rfl
    | _ => exact h.elim
  | selectStation role choice =>
    cases b with
    | selectStation role' choice' =>
      change choice = none at hu
      subst hu
      exact h.2.2.2.2.2.2.2.2.1
    | _ => exact h.elim
  | _ => exact hu.elim

theorem bound_backward {f : ℕ → ℕ} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) (hb : ¬ Unbound b) : ¬ Unbound a :=
  fun hu => hb (unbound_forward h hu)

theorem reindex_comp_bound (f g : ℕ → ℕ) {a : AuthSource code hcode hseed} (hu : ¬ Unbound a) :
    AuthSource.reindex g (AuthSource.reindex f a) = AuthSource.reindex (g ∘ f) a :=
  strict hu (source_comp f g a _ _ (source_reindex f a) (source_reindex g _))

namespace TowerData

variable (T : TowerData code hcode hseed)

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms strict

open Tile.Construction.Tower.Sites in
#print axioms reindex_comp_bound

open Tile.Construction.Tower.Sites in
#print axioms TowerData.lvl_edge_unbound



end

-- source: Tile.Construction.Tower.Records
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.AuthEdgeReindex

open Classical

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

namespace TowerData

variable (T : TowerData code hcode hseed)

theorem coh_stage {s n : ℕ} (hsn : s ≤ n) (o : T.Occ s) (p : T.Occ n) (hp : T.pos n p = T.pos s o)
    (hb : ¬ Unbound (T.reg n p) ∨ s = n) :
    AuthSource.reindex (T.g n) (T.reg n p) = AuthSource.reindex (T.g s) (T.reg s o) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hsn
  have hocc := T.iter_occ_of_pos s k hp
  have hsrc := T.source_iter s k o
  rw [hocc] at hsrc
  rcases hb with hb | hb
  · have hb0 := bound_backward hsrc hb
    rw [strict hb0 hsrc,reindex_comp_bound _ _ hb0,T.g_iter]
  · obtain rfl : k = 0 := by omega
    have : p = o := T.occ_eq hp
    subst this
    rfl

/-- The limit record of a site read at a later stage, for a bound record or the snapshot. -/
theorem coh {n : ℕ} (p : T.Occ n) (hle : T.snap (T.pos n p) ≤ n)
    (hb : ¬ Unbound (T.reg n p) ∨ T.snap (T.pos n p) = n) :
    T.R (T.site n p) = AuthSource.reindex (T.g n) (T.reg n p) :=
  (T.coh_stage hle (T.snapOcc (T.present_pos n p)) p (T.snapOcc_pos _).symm hb).symm

section Good

variable {p : Position 3} (hp : T.Present p)

end Good

theorem regL_occL_proof {n : ℕ} (p : T.Occ n) (hle : T.snap (T.pos n p) ≤ n)
    (hb : ¬ Unbound (T.reg n p) ∨ T.snap (T.pos n p) = n) :
    (T.regL (T.occL n p)).source = AuthSource.reindex (T.g n) (T.reg n p) := by
  rw [T.regL_source,T.lsite_occL]
  exact T.coh p hle hb

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms TowerData.coh

open Tile.Construction.Tower.Sites in
#print axioms TowerData.rawL



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Tower in
open Tile.Construction.Tower.Sites in
open Tile.Construction.Tower.Sites.TowerData in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Tower.RecordReindex in
open Tile.Construction.Tower.AuthEdgeReindex in
open Classical in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (T : TowerData code hcode hseed) {n : ℕ} (p : T.Occ n) (hle : T.snap (T.pos n p) ≤ n)
    (hb : ¬ Unbound (T.reg n p) ∨ T.snap (T.pos n p) = n),
    (T.regL (T.occL n p)).source = AuthSource.reindex (T.g n) (T.reg n p) :=
  @Tile.Construction.Tower.Sites.TowerData.regL_occL_proof
end

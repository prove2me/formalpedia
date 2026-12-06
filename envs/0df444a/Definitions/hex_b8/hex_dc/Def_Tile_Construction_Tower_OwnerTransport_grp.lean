-- Prove2me | Definitions.hex_b8.hex_dc.Def_Tile_Construction_Tower_OwnerTransport_grp
-- name    : Tile_Construction_Tower_OwnerTransport_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:20:01.757149+00:00
-- url     : https://prove2.me/theorems/b8dc8b73-5534-54a7-bdac-fcf1f7d59f97
-- title:
--   Tower.OwnerTransport and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Tower.FrozenBirthContract`, `Tile.Construction.Tower.OwnerTransport`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/FrozenBirthContract.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/OwnerTransport.lean

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0

-- source: Tile.Construction.Tower.FrozenBirthContract
section

set_option autoImplicit false

namespace Tile.Construction.Tower.FrozenBirthContract

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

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

/-- A source certificate from actual records on a history, with the roots
supplied by the envelope consequence `CleanAndRootOwnership`. -/
def packSource (clean : CleanAndRootOwnership code hcode hseed)
    {X : (simulator code hcode hseed).State} (H : SourceHistory code hcode hseed X)
    (raw : RawSkeleton H) (anc : AuthenticatedAncestry raw)
    (mat : SourceMaterial.AuthenticatedMaterials anc) :
    SourceCertificate code hcode hseed X :=
  ⟨H, raw, anc, mat, (clean X H raw anc mat).1⟩

/-- the source analysis §2.2, exactly: one actual attachment after a finite chosen prefix,
on its prescribed appended history, old sources copied literally, `rankMap = id`.
This is the export the constructive setting-B induction must provide. -/
def FrozenFiniteBirth (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (clean : CleanAndRootOwnership code hcode hseed) : Prop :=
  ∀ {G : (simulator code hcode hseed).State} (c : SourceCertificate code hcode hseed G)
    (ps : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState ps G)
    (_history_eq : c.history = SourceHistory.finite ps run)
    (p : (simulator code hcode hseed).Placement)
    (enabled : (simulator code hcode hseed).CanAttach G p.position p.tile),
    ∃ (raw : RawSkeleton (SourceHistory.finite (ps ++ [p])
        (System.PlacementRun.snoc (simulator code hcode hseed) run (placement := p) enabled rfl)))
      (anc : AuthenticatedAncestry raw)
      (mat : SourceMaterial.AuthenticatedMaterials anc),
      ∃ e : SourceEmbedding c (packSource clean _ raw anc mat),
        e.history.rankMap = id ∧
        ∀ old, (anc.registration (e.occurrence old)).source =
          (c.ancestry.registration old).source

end

end Tile.Construction.Tower.FrozenBirthContract



end

-- source: Tile.Construction.Tower.OwnerTransport
section

set_option autoImplicit false

namespace Tile.Construction.Tower.OwnerTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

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

/-- Strict outgoing transport keeps the word sender. -/
theorem outgoingPiece_sender (f : Nat → Nat) (piece : SourcePiece) :
    (SourceTransport.outgoingPiece f piece).context.word.sender = piece.context.word.sender := by
  cases piece <;> rfl

/-- Every dispatch piece's word has its root's sender. -/
theorem dispatch_word_sender (piece : Dispatch.SourcePiece) :
    piece.word.sender = piece.root.word.sender := by
  cases piece <;> rfl

/-- Strict dispatch transport reindexes the root only. -/
theorem dispatchPiece_root (f : Nat → Nat) (piece : Dispatch.SourcePiece) :
    (SourceTransport.dispatchPiece f piece).root = SourceTransport.dispatchRoot f piece.root := by
  cases piece <;> rfl

theorem dispatchPiece_sender (f : Nat → Nat) (piece : Dispatch.SourcePiece) :
    (SourceTransport.dispatchPiece f piece).word.sender = piece.word.sender := by
  rw [dispatch_word_sender,dispatch_word_sender,dispatchPiece_root]
  rfl

theorem pendingOutgoing_owner {f : Nat → Nat} {a b : Occurrence}
    (h : SourceTransport.PendingOutgoing f a b) : b.owner = a.owner := by
  unfold SourceTransport.PendingOutgoing at h
  split at h
  · rename_i w d p c old w' d' p' c' next ha hb
    unfold Occurrence.owner
    rw [ha,hb]
    change w'.sender = w.sender
    rw [h.1]
    rfl
  · exact h.elim

theorem outgoing_owner {f : Nat → Nat} {a b : Occurrence}
    (h : SourceTransport.Outgoing f a b) : b.owner = a.owner := by
  rcases h with ⟨-,-,-,-,⟨hs,-⟩ | hp⟩
  · unfold Occurrence.owner
    rw [hs]
    exact outgoingPiece_sender f a.source
  · exact pendingOutgoing_owner hp

theorem pendingDispatch_owner {f : Nat → Nat} {a b : Dispatch.Occurrence}
    (h : SourceTransport.PendingDispatch f a b) : b.owner = a.owner := by
  unfold SourceTransport.PendingDispatch at h
  split at h
  · rename_i root phase c old root' phase' c' next ha hb
    unfold Dispatch.Occurrence.owner Dispatch.Occurrence.word
    rw [dispatch_word_sender,dispatch_word_sender,ha,hb]
    change root'.word.sender = root.word.sender
    rw [h.1]
    rfl
  · exact h.elim

theorem dispatching_owner {f : Nat → Nat} {a b : Dispatch.Occurrence}
    (h : SourceTransport.Dispatching f a b) : b.owner = a.owner := by
  rcases h with ⟨-,-,-,⟨hs,-⟩ | hp⟩
  · unfold Dispatch.Occurrence.owner Dispatch.Occurrence.word
    rw [hs]
    exact dispatchPiece_sender f a.source
  · exact pendingDispatch_owner hp

/-- L1: every metadata-preservation step keeps the computed owner. -/
theorem source_owner (f : Nat → Nat) {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) : b.owner = a.owner := by
  cases a <;> cases b <;> simp only [SourceTransport.Source] at h
  · obtain ⟨hc,-⟩ := h
    simp only [AuthSource.owner]
    rw [hc]
    rfl
  · simp only [AuthSource.owner]
    rw [h.1]
    rfl
  · simp only [AuthSource.owner]
    rw [h.1.1]
    rfl
  · exact dispatching_owner h
  · exact outgoing_owner h

/-- The owner named by a stage tag. -/
def stageOwner : SourceMaterial.Stage code → Position 2
  | .receiver context _ => context.receiver
  | .select data => data.word.sender
  | .dispatch root _ => root.word.sender
  | .outgoing context _ => context.word.sender

/-- L4: a record's stage tag determines its owner. -/
theorem stage_owner {s : AuthSource code hcode hseed} {t : SourceMaterial.Stage code}
    (h : SourceMaterial.stage s = some t) : stageOwner t = s.owner := by
  cases s with
  | receiver context role =>
    cases role <;> simp only [SourceMaterial.stage, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> rfl
  | selectStation role choice =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl
  | selectReturn role choice =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl
  | dispatch role =>
    rcases role with ⟨ref,parent,source,index,choice,choiceEq⟩
    cases source <;> simp only [SourceMaterial.stage, Option.some.injEq] at h <;> subst h <;> rfl
  | outgoing role =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl

/-- Two records with the same stage tag have the same owner. -/
theorem owner_eq_of_stage {s s' : AuthSource code hcode hseed} {t : SourceMaterial.Stage code}
    (h : SourceMaterial.stage s = some t) (h' : SourceMaterial.stage s' = some t) :
    s.owner = s'.owner :=
  (stage_owner h).symm.trans (stage_owner h')

end

end Tile.Construction.Tower.OwnerTransport



end



-- Prove2me | Definitions.hex_22.hex_ef.Def_Tile_Construction_Progress_PostDecode_grp
-- name    : Tile_Construction_Progress_PostDecode_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:18:34.950063+00:00
-- url     : https://prove2.me/theorems/22ef864d-2c05-5b2c-9746-29e4c114eb1a
-- title:
--   Progress.PostDecode and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Progress.FirstMissing`, `Tile.Construction.Progress.LosingIntake`, `Tile.Construction.Progress.OwnerDescent`, `Tile.Construction.Progress.PostDecode`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/FirstMissing.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/LosingIntake.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/OwnerDescent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/PostDecode.lean

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0

-- source: Tile.Construction.Progress.FirstMissing
section

set_option autoImplicit false

namespace Tile.Construction.Progress.FirstMissing

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The parent condition of one script entry `i`: a face `e` whose neighbour
site carries, either earlier in the script or already exactly in `X`, a tile
bonding to the entry's tile with at least the system threshold. -/
def ParentAt (S : System d Label) (X : RawAssembly d (GluePort Label))
    (script : List (Position d × TileType d (GluePort Label))) (i : Fin script.length) : Prop :=
  ∃ (e : Direction d) (neighbor : TileType d (GluePort Label)),
    S.temperature ≤ bondStrength S.glue.interactionLaw (script.get i).2 neighbor e ∧
      ((∃ j : Fin script.length, j.val < i.val ∧
          (script.get j).1 = Position.translate e.step (script.get i).1 ∧
          (script.get j).2 = neighbor) ∨
        X (Position.translate e.step (script.get i).1) = some neighbor)

/-- Each listed site of `X` is vacant or carries exactly its prescribed tile. -/
def Compatible (X : RawAssembly d (GluePort Label))
    (script : List (Position d × TileType d (GluePort Label))) : Prop :=
  ∀ a ∈ script, X a.1 = none ∨ X a.1 = some a.2

/-- The static parent condition of entry `i`: an earlier script entry at a face
neighbour bonding with at least the threshold. It implies `ParentAt` at every
assembly. -/
def ScriptParent (S : System d Label)
    (script : List (Position d × TileType d (GluePort Label))) (i : Fin script.length) : Prop :=
  ∃ (e : Direction d) (j : Fin script.length), j.val < i.val ∧
    (script.get j).1 = Position.translate e.step (script.get i).1 ∧
    S.temperature ≤ bondStrength S.glue.interactionLaw (script.get i).2 (script.get j).2 e

end Tile.Construction.Progress.FirstMissing



end

-- source: Tile.Construction.Progress.LosingIntake
section

set_option autoImplicit false

namespace Tile.Construction.Progress.LosingIntake

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.Bands (Band)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The closed selected cone `x ≤ 0, y ≤ 0, (y = 0 → x = 0)`. -/
def Cone (v : Tile.Construction.Model.Scale.Pt) : Prop := v.1 ≤ 0 ∧ v.2.1 ≤ 0 ∧
    (v.2.1 = 0 → v.1 = 0)

section Ret

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Ret

end

end Tile.Construction.Progress.LosingIntake



end

-- source: Tile.Construction.Progress.OwnerDescent
section

set_option autoImplicit false

namespace Tile.Construction.Progress.OwnerDescent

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

/-- Backward strong induction on birth rank along the chosen positive parents. -/
theorem exists_ancestor {P Q : AuthSource code hcode hseed → Prop}
    (init : ∀ (s : AuthSource code hcode hseed) (parent self :
        Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      s.Initial parent self → P s → Q s)
    (edge : ∀ (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (s t : AuthSource code hcode hseed),
      AuthSourceEdge ref s t → P t → Q t ∨ P s)
    {source : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed source}
    {raw : RawSkeleton history} (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (h : P (ancestry.registration child).source) :
    ∃ c : history.NonseedOccurrence,
      history.rank c ≤ history.rank child ∧ Q (ancestry.registration c).source := by
  suffices key : ∀ k : Nat, ∀ child : history.NonseedOccurrence, history.rank child = k →
      P (ancestry.registration child).source →
      ∃ c : history.NonseedOccurrence,
        history.rank c ≤ history.rank child ∧ Q (ancestry.registration c).source from
    key _ child rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro child hk hP
    rcases ancestry.source_edge child with hinit | ⟨parent,href,hedge⟩
    · exact ⟨child,le_rfl,init _ _ _ hinit hP⟩
    · rcases edge _ _ _ hedge hP with hQ | hPs
      · exact ⟨child,le_rfl,hQ⟩
      · have hlt : history.rank parent < history.rank child := by
          have hearlier := (raw.parent child).atom.earlier
          rw [href] at hearlier
          exact hearlier
        obtain ⟨c,hc,hQ⟩ := ih _ (hk ▸ hlt) parent rfl hPs
        exact ⟨c,hc.trans hlt.le,hQ⟩

/-- Owner-`y` SELECT, RET, CD and claim material. -/
def SelectDescent (y : Position 2) : AuthSource code hcode hseed → Prop
  | .receiver context .claim => context.receiver = y
  | .receiver context (.ret _) => context.receiver = y
  | .receiver context (.cd _) => context.receiver = y
  | .selectStation role _ => role.word.sender = y
  | .selectReturn role _ => role.word.sender = y
  | _ => False

/-- An owner-`y` centre claim. -/
def ClaimOf (y : Position 2) : AuthSource code hcode hseed → Prop
  | .receiver context .claim => context.receiver = y
  | _ => False

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

end State

section Owner

open Tile.Construction.Passes.Out.OutgoingSource

theorem dispatch_piece_sender (p : Dispatch.SourcePiece) : p.word.sender = p.root.word.sender := by
  cases p <;> rfl

theorem dispatch_owner_root (r : Dispatch.Occurrence) : r.owner = r.source.root.word.sender :=
  dispatch_piece_sender r.source

theorem dispatch_pieceJoin_root {a b : Dispatch.SourcePiece} (h : Dispatch.PieceJoin a b) :
    a.root = b.root := by
  cases h <;> rfl

theorem dispatch_pending_root {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) : parent.source.root = child.source.root := by
  unfold Dispatch.PendingRefinement at h
  split at h
  · rename_i hp hc
    rw [hp,hc]
    exact h.1
  · exact h.elim

theorem dispatch_fanBranch_root {parent child : Dispatch.Occurrence}
    (h : Dispatch.FanBranch parent child) : parent.source.root = child.source.root := by
  unfold Dispatch.FanBranch at h
  split at h
  · rename_i hp hc
    rw [hp,hc]
    exact h.1
  · exact h.elim

/-- Every dispatch source edge keeps the owner. -/
theorem dispatch_successor_owner {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) : before.owner = after.owner := by
  rw [dispatch_owner_root,dispatch_owner_root]
  obtain ⟨graph,-⟩ := h
  cases graph with
  | serial source => rw [source]
  | pending index refine => rw [dispatch_pending_root refine]
  | join join => rw [dispatch_pieceJoin_root join]
  | fanBranch branch => rw [dispatch_fanBranch_root branch]

/-- The BF launcher of a FAN gate keeps the owner. -/
theorem dispatch_outgoing_owner {before : Dispatch.Occurrence} {after : Occurrence}
    (h : Dispatch.OutgoingSuccessor before after) : before.owner = after.owner := by
  obtain ⟨graph,-⟩ := h
  unfold Dispatch.OutgoingJoin at graph
  rw [dispatch_owner_root]
  unfold Occurrence.owner
  split at graph
  · rename_i root live bay word side odd column trace hp hc
    have e1 := congrArg (fun s => s.root.word.sender) hp
    have e2 := congrArg (fun s => s.context.word.sender) hc
    rw [e1,e2]
    show root.word.sender = word.sender
    rw [graph.1]
    rfl
  · exact graph.elim

/-- An outgoing handoff keeps the word sender. -/
theorem handoff_sender {piece : SourcePiece} {frame : NativeFrame} {ctx : RunContext}
    {f : NativeFrame} (h : piece.handoff frame = some (.outgoing ctx f)) :
    ctx.word.sender = piece.context.word.sender := by
  cases piece <;> simp only [SourcePiece.handoff, travelReceiver] at h <;>
    first
      | (cases h; rfl)
      | (cases h)
      | (split at h <;> first | (cases h; rfl) | (cases h))

theorem outgoing_pending_sender {parent child : Occurrence}
    (h : PendingRefinement parent child) :
    parent.source.context.word.sender = child.source.context.word.sender := by
  unfold PendingRefinement at h
  split at h
  · rename_i w d p c before w' d' p' c' after hp hc
    have e1 := congrArg (fun s => s.context.word.sender) hp
    have e2 := congrArg (fun s => s.context.word.sender) hc
    rw [e1,e2]
    show w.sender = w'.sender
    rw [h.1]
  · exact h.elim

/-- Every outgoing source edge keeps the owner. -/
theorem outgoing_successor_owner {before after : Occurrence}
    (h : SourceSuccessor before after) : before.owner = after.owner := by
  unfold Occurrence.owner
  obtain ⟨graph,-⟩ := h
  cases graph with
  | serial source => rw [source]
  | pending frame index refine => exact outgoing_pending_sender refine
  | join join => rw [PieceJoin.context_eq join]
  | handoff target => exact (handoff_sender target).symm

end Owner

/-- Owner-`y` dispatch, outgoing and SELECT-return material. -/
def PostDescent (y : Position 2) : AuthSource code hcode hseed → Prop
  | .selectReturn role _ => role.word.sender = y
  | .dispatch role => role.owner = y
  | .outgoing role => role.owner = y
  | _ => False

/-- An owner-`y` SELECT return. -/
def ReturnOf (y : Position 2) : AuthSource code hcode hseed → Prop
  | .selectReturn role _ => role.word.sender = y
  | _ => False

section State2

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

end State2

end

end Tile.Construction.Progress.OwnerDescent



end

-- source: Tile.Construction.Progress.PostDecode
section

set_option autoImplicit false

namespace Tile.Construction.Progress.PostDecode

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.OwnerDescent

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

/-- OPEN (M4 §1 NoPostSelectBeforeDecode, M1/M2: "reverse actual ancestry to a
completed canonical SELECT row; its earlier semantic TAKE"): an actual SELECT
return occurrence has an actual registered semantic TAKE station of its sender. -/
def ReturnHasTake (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectReturn role choice →
      ∃ (a : (SourceHistory.finite placements run).NonseedOccurrence) (sr : SelectStationRole)
        (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        (ancestry.registration a).source = .selectStation sr c ∧ sr.IsTake ∧
          sr.word.sender = role.word.sender

end

end Tile.Construction.Progress.PostDecode



end



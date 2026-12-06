-- Prove2me | Definitions.hex_4c.hex_9e.Def_Tile_Construction_Progress_ReceiverIdentity
-- name    : Tile_Construction_Progress_ReceiverIdentity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:39:59.315705+00:00
-- url     : https://prove2.me/theorems/4c9e76e3-0eb6-5259-b6e5-4871061c3d70
-- title:
--   Tile.Construction.Progress.ReceiverIdentity
-- statement:
--   M4: identity of the actual receiver context.
--
--   Definition layer of module `Tile.Construction.Progress.ReceiverIdentity` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/ReceiverIdentity.lean

import Definitions.hex_22.hex_ef.Def_Tile_Construction_Progress_PostDecode_grp

set_option autoImplicit false

namespace Tile.Construction.Progress.ReceiverIdentity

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

/-- Birth rank identifies the occurrence. -/
theorem rank_injective {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source) {a b : history.NonseedOccurrence}
    (h : history.rank a = history.rank b) : a = b := by
  cases history with
  | finite placements run => exact Fin.ext h
  | omega src trace finish_eq => exact h

/-- In a finite actual history each site is placed at most once. -/
theorem finite_occurrence_eq_of_position {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {a b : (SourceHistory.finite placements run).NonseedOccurrence}
    (h : ((SourceHistory.finite placements run).placement a).position =
      ((SourceHistory.finite placements run).placement b).position) : a = b := by
  change Fin placements.length at a b
  have hnodup := run.positions_nodup (simulator code hcode hseed)
  change (placements.get a).position = (placements.get b).position at h
  have ha : (placements.map System.Placement.position).get
      ⟨a.val,by rw [List.length_map]; exact a.isLt⟩ = (placements.get a).position := by
    simp
  have hb : (placements.map System.Placement.position).get
      ⟨b.val,by rw [List.length_map]; exact b.isLt⟩ = (placements.get b).position := by
    simp
  have := (List.Nodup.get_inj_iff hnodup).mp (ha.trans (h.trans hb.symm))
  exact Fin.ext (by simpa using this)

/-- Material of context `c`. -/
def MaterialOf (c : ReceiverContext code) (s : AuthSource code hcode hseed) : Prop :=
  ∃ role : ReceiverRole hcode hseed c, s = .receiver c role

/-- The first Q6 tile of context `c`. -/
def FirstQ6Of (c : ReceiverContext code) (s : AuthSource code hcode hseed) : Prop :=
  ∃ (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length),
    s = .receiver c (.q6 column index) ∧ column.val = 0 ∧ index.val = 0

theorem materialOf_init (c : ReceiverContext code) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : MaterialOf c s) : FirstQ6Of c s := by
  obtain ⟨role,rfl⟩ := hP
  cases role with
  | q6 column index =>
    obtain ⟨-,-,-,-,-,-,-,-,hcol,hidx⟩ := h
    exact ⟨column,index,rfl,hcol,hidx⟩
  | chain => exact h.elim
  | probe => exact h.elim
  | reset => exact h.elim
  | apex => exact h.elim
  | claim => exact h.elim
  | ret => exact h.elim
  | cd => exact h.elim

theorem materialOf_edge (c : ReceiverContext code)
    (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : MaterialOf c t) : FirstQ6Of c t ∨ MaterialOf c s := by
  obtain ⟨role,hrole⟩ := hP
  cases hedge with
  | receiver context before after edge =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,-⟩ := hrole
    exact Or.inr ⟨before,rfl⟩
  | outgoingReceiver before context column index target last gate firstColumn first =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,-⟩ := hrole
    exact Or.inl ⟨column,index,rfl,firstColumn,first⟩
  | receiverSelect => cases hrole
  | selectStation => cases hrole
  | selectReset => cases hrole
  | selectReturn => cases hrole
  | selectDispatch => cases hrole
  | dispatch => cases hrole
  | dispatchOutgoing => cases hrole
  | outgoing => cases hrole

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

/-- Every actual receiver occurrence of `c` descends from `c`'s HEAD: an
occurrence registered as `c`'s first Q6 tile, born no later, whose birth is
`c.head` and which lies at `c.headPosition` with the HEAD tile. -/
theorem receiver_head_root (ancestry : AuthenticatedAncestry raw)
    {child : history.NonseedOccurrence} {c : ReceiverContext code}
    {role : ReceiverRole hcode hseed c}
    (hreg : (ancestry.registration child).source = .receiver c role) :
    ∃ head : history.NonseedOccurrence,
      history.rank head ≤ history.rank child ∧
      FirstQ6Of c (ancestry.registration head).source ∧
      c.head = .birth (history.rank head) ∧
      (history.placement head).position = c.headPosition ∧
      (history.placement head).tile = AuthSource.receiverHeadTile c := by
  have hP : MaterialOf c (ancestry.registration child).source := ⟨role,hreg⟩
  obtain ⟨head,hle,hQ⟩ := exists_ancestor (materialOf_init c) (materialOf_edge c) ancestry child hP
  refine ⟨head,hle,hQ,?_⟩
  obtain ⟨column,index,hq,hcol,hidx⟩ := hQ
  have hroot := (ancestry.registration head).root_bound
  rw [hq] at hroot
  obtain ⟨⟨h',hh',-,hpos,htile⟩,hself⟩ := hroot
  have hselfeq : c.head = .birth (history.rank head) := hself hcol hidx
  have hrank : history.rank h' = history.rank head := by
    rw [hh'] at hselfeq
    injection hselfeq
  have heq : h' = head := rank_injective history hrank
  subst heq
  exact ⟨hselfeq,hpos,htile⟩

end State

end

end Tile.Construction.Progress.ReceiverIdentity



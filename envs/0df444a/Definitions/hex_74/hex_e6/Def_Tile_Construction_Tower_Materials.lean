-- Prove2me | Definitions.hex_74.hex_e6.Def_Tile_Construction_Tower_Materials
-- name    : Tile_Construction_Tower_Materials
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:49:13.324317+00:00
-- url     : https://prove2.me/theorems/74e60890-ccf3-5775-91ca-d3f466255a6b
-- title:
--   Tile.Construction.Tower.Materials
-- statement:
--   Authenticated materials at the level snapshots of the tower limit.
--
--   Definition layer of module `Tile.Construction.Tower.Materials` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Tower_Sites_TowerData_cneed_lvl`, `Tile_Construction_Tower_Sites_TowerData_regL_occL`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Materials.lean

import Definitions.hex_b0.hex_1f.Def_Tile_Construction_Tower_Records_part2
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.RecordReindex Tile.Construction.Tower.RecipeReindex

open Tile.Construction.Tower.HseKeptMaterials SourceMaterial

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

theorem outgoing_handoff_bound (r : Occurrence) {target : HandoffTarget}
    (h : r.source.handoff r.frame = some target) :
    ¬ Unbound (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r) := by
  intro hu
  rcases r with ⟨ref,parent,src,frame,fe,ne,idx,ch,ce⟩
  cases src <;> first | exact (hu.2 : False).elim | simp [SourcePiece.handoff] at h

/-- Every auxiliary of an installed recipe is a bound source. -/
theorem aux_bound {target : Stage code} {need : Need}
    (q : Recipe code hcode hseed target need) {s : AuthSource code hcode hseed}
    (ha : s ∈ q.auxiliary) : ¬ Unbound s := by
  cases q with
  | incoming context phase need allowed gate writer target =>
    simp only [Recipe.auxiliary,List.mem_singleton] at ha
    subst ha
    exact outgoing_handoff_bound gate target
  | selectPhaseZero =>
    simp only [Recipe.auxiliary,List.mem_singleton] at ha
    subst ha
    exact id
  | fanOutgoing context frame need gate writer root live bay source =>
    simp only [Recipe.auxiliary,List.mem_singleton] at ha
    subst ha
    intro hu
    have h := hu.2
    rw [source] at h
    exact h
  | outgoing context frame need gate writer target =>
    simp only [Recipe.auxiliary,List.mem_singleton] at ha
    subst ha
    exact outgoing_handoff_bound gate target
  | delayFinal context frame need gate writer run deposit source target =>
    simp only [Recipe.auxiliary,List.mem_singleton] at ha
    subst ha
    exact outgoing_handoff_bound gate target
  | _ => simp [Recipe.auxiliary] at ha

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- An unbound chosen writer is coupled to the consuming stage's level. -/
theorem writer_unbound_lvl {target : Stage code} {need : Need}
    (q : Recipe code hcode hseed target need) {s : AuthSource code hcode hseed}
    (hw : q.writer = some s) (hu : Unbound s) : T.lvl s = T.stageLvl target := by
  cases q with
  | receiver => simp only [Recipe.writer,Option.some.injEq] at hw; subst hw; exact hu.elim
  | selectReceiver => simp only [Recipe.writer,Option.some.injEq] at hw; subst hw; exact hu.elim
  | incoming context phase need allowed gate writer target last gateRef sameSource =>
    simp only [Recipe.writer,Option.some.injEq] at hw; subst hw
    obtain ⟨w,pass,p,hgate,-⟩ := Tile.Construction.Tower.PredSeams.handoff_q6_frame target
    rw [hgate] at sameSource
    rcases writer with ⟨ref,parent,src,frame,fe,ne,idx,ch,ce⟩
    cases src <;> first | exact (hu.2 : False).elim | simp [SourcePiece.context] at sameSource
  | seed => simp [Recipe.writer] at hw
  | dispatchPrevious root phase need writer previous =>
    simp only [Recipe.writer,Option.some.injEq] at hw; subst hw
    change T.hgt writer.owner = T.hgt root.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.dispatch_owner_root,
        Tile.Construction.Passes.Cbp.MaterialStep.precedes_root previous]
  | selectPhaseZero root phase need zero final choice writer allowed word owner =>
    simp only [Recipe.writer,Option.some.injEq] at hw; subst hw
    cases writer with
    | selectStation role ch =>
      change T.hgt role.word.sender = T.hgt root.word.sender
      rw [allowed.1,owner]
    | selectReturn => exact hu.elim
    | _ => exact allowed.elim
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed =>
    simp only [Recipe.writer,Option.some.injEq] at hw; subst hw
    change T.hgt writer.owner = T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.dispatch_owner_root,
        Tile.Construction.Passes.Cbp.MaterialStep.fanWriter_root allowed,word]
    rfl
  | outgoing context frame need gate writer target last sameSource =>
    simp only [Recipe.writer,Option.some.injEq] at hw; subst hw
    change T.hgt writer.source.context.word.sender = T.hgt context.word.sender
    rw [sameSource,Tile.Construction.Progress.OwnerDescent.handoff_sender target]
  | delayFinal context frame need gate writer run deposit source target last allowed =>
    simp only [Recipe.writer,Option.some.injEq] at hw; subst hw
    change T.hgt writer.source.context.word.sender = T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.handoff_sender target,source]
    rcases writer with ⟨ref,parent,wsource,frame',fe,nw,idx,ch,ce⟩
    cases wsource <;> simp only [DelayWriter] at allowed <;>
      first | exact allowed.elim | (obtain ⟨h,-⟩ := allowed; simp only
                                      [SourcePiece.context,DelayRun.word,h])

section Material

variable (y : T.LH.NonseedOccurrence) {Tg : Stage code}
  (hT : stage (T.reg (T.NY y) (T.XY y)) = some Tg)

abbrev chosenMaterial := (T.cs (T.NY y)).materials.material (T.XY y) Tg hT

theorem material_entry_snap :
    T.snap (T.pos _ (T.chosenMaterial y hT).entry) = T.NY y := by
  rw [T.snap_eq_of_lvl (T.entry_lvl hT),T.snap_pos_XY]

theorem material_entry_source :
    (T.regL (T.occL _ (T.chosenMaterial y hT).entry)).source =
      AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.chosenMaterial y hT).entry) :=
  T.regL_occL _ (le_of_eq (T.material_entry_snap y hT)) (Or.inr (T.material_entry_snap y hT))

theorem material_decoration_good {entry : T.Occ (T.NY y)} {own : Position 2}
    {src : AuthSource code hcode hseed}
    (r : RegisteredEarlier (T.cs (T.NY y)).ancestry entry own src)
    (hneed : ∀ z, T.RegNeed r z → T.CNeed _ (T.XY y) z entry) :
    ∀ dc, r.decoration = .represented dc → ∀ cell mem,
      Tile.Construction.Tower.BindingReindex.RefGood (T.Good (T.NY y) entry)
          (commitAtom dc cell mem).ref := by
  intro dc hd cell mem
  cases hr : (commitAtom dc cell mem).ref with
  | seed q => trivial
  | birth m =>
    have hm := (commitAtom dc cell mem).earlier
    rw [hr] at hm
    obtain ⟨z,hz⟩ := Tile.Construction.Tower.HseKeep.exists_rank_of_lt (T.cs (T.NY y)).history hm
    change T.Good (T.NY y) entry m
    rw [← hz]
    exact T.good_of_edge (fun _ => T.edge_of_cneed (T.lsite y).2
      (hneed z (Or.inr ⟨dc,cell,mem,hd,hr.trans (congrArg EntryRef.birth hz).symm⟩)))

def registeredMaterialL {entry : T.Occ (T.NY y)} {own own' : Position 2}
    {src src' : AuthSource code hcode hseed}
    (r : RegisteredEarlier (T.cs (T.NY y)).ancestry entry own src)
    (hneed : ∀ z, T.RegNeed r z → T.CNeed _ (T.XY y) z entry)
    (hsource : (T.regL (T.occL _ r.occurrence)).source = AuthSource.reindex (T.g (T.NY y)) src)
    (hs : AuthSource.reindex (T.g (T.NY y)) src = src') (ho : own = own') :
    RegisteredEarlier T.ancL (T.occL _ entry) own' src' where
  occurrence := T.occL _ r.occurrence
  source_eq := hsource.trans hs
  earlier := by
    rw [T.rank_occL,T.rank_occL]
    exact T.g_edge (T.edge_of_cneed (T.lsite y).2 (hneed _ (Or.inl rfl)))
  decoration := Tile.Construction.Tower.HseKeptAncestry.castDecoration (by rw [← hs,owner_reindex])
      ho
    (Tile.Construction.Tower.PointedReindex.decoration_reindex (T.good_lookup (T.NY y) entry)
      (T.good_lt (T.NY y) entry) (T.rank_occL _ entry) r.decoration
      (T.material_decoration_good y r hneed))

theorem writer_material_source (i : Fin (needs hcode hseed Tg).length)
    {src : AuthSource code hcode hseed} (hs : ((T.chosenMaterial y hT).recipe i).writer =
        some src) :
    (T.regL (T.occL _ (((T.chosenMaterial y hT).realized i).writer src hs).occurrence)).source =
      AuthSource.reindex (T.g (T.NY y)) src := by
  let r := ((T.chosenMaterial y hT).realized i).writer src hs
  have hsrc : T.reg (T.NY y) r.occurrence = src := r.source_eq
  have hneed : T.CNeed _ (T.XY y) r.occurrence (T.chosenMaterial y hT).entry :=
    ⟨Tg,hT,rfl,i,Or.inl ⟨src,hs,Or.inl rfl⟩⟩
  have hlvl := (T.cneed_lvl hneed).1.trans_eq (T.entry_lvl hT)
  have hsnap : T.snap (T.pos _ r.occurrence) ≤ T.NY y := by
    have h := T.snap_le_of_lvl hlvl
    rw [T.snap_pos_XY] at h
    exact h
  have hcoh : ¬ Unbound (T.reg _ r.occurrence) ∨ T.snap (T.pos _ r.occurrence) = T.NY y := by
    by_cases hu : Unbound src
    · right
      have he : T.lvl (T.reg _ r.occurrence) = T.lvl (T.reg _ (T.XY y)) := by
        rw [hsrc,T.lvl_of_stage hT]
        exact T.writer_unbound_lvl _ hs hu
      rw [T.snap_eq_of_lvl he,T.snap_pos_XY]
    · left
      rw [hsrc]
      exact hu
  rw [T.regL_occL r.occurrence hsnap hcoh,hsrc]

theorem aux_material_source (i : Fin (needs hcode hseed Tg).length)
    {src : AuthSource code hcode hseed} (hs : src ∈ ((T.chosenMaterial y hT).recipe i).auxiliary) :
    (T.regL (T.occL _ (((T.chosenMaterial y hT).realized i).auxiliary src hs).occurrence)).source =
      AuthSource.reindex (T.g (T.NY y)) src := by
  let r := ((T.chosenMaterial y hT).realized i).auxiliary src hs
  have hsrc : T.reg (T.NY y) r.occurrence = src := r.source_eq
  have hneed : T.CNeed _ (T.XY y) r.occurrence (T.chosenMaterial y hT).entry :=
    ⟨Tg,hT,rfl,i,Or.inr ⟨src,hs,Or.inl rfl⟩⟩
  have hlvl := (T.cneed_lvl hneed).1.trans_eq (T.entry_lvl hT)
  have hsnap : T.snap (T.pos _ r.occurrence) ≤ T.NY y := by
    have h := T.snap_le_of_lvl hlvl
    rw [T.snap_pos_XY] at h
    exact h
  rw [T.regL_occL r.occurrence hsnap (Or.inl (by rw [hsrc]; exact aux_bound _ hs)),hsrc]

def realizedMaterialL (i : Fin (needs hcode hseed Tg).length) :
    Realized T.ancL (T.occL _ (T.chosenMaterial y hT).entry) (T.regL y).source.owner
      (Recipe.reindex (T.g (T.NY y)) ((T.chosenMaterial y hT).recipe i)) where
  writer src hs := T.registeredMaterialL y
    (((T.chosenMaterial y hT).realized i).writer _ (Option.some_get (writer_isSome hs)).symm)
    (fun z hz => ⟨Tg,hT,rfl,i,Or.inl ⟨_,_,hz⟩⟩)
    (T.writer_material_source y hT i _) (writer_get_eq hs) (owner_reindex _ _).symm
  auxiliary src hs := T.registeredMaterialL y
    (((T.chosenMaterial y hT).realized i).auxiliary (choose (aux_exists hs))
        (choose_spec (aux_exists hs)).1)
    (fun z hz => ⟨Tg,hT,rfl,i,Or.inr ⟨_,_,hz⟩⟩)
    (T.aux_material_source y hT i _) (choose_spec (aux_exists hs)).2 (owner_reindex _ _).symm

/-- The exact finite chosen entry material, transported to the limit. -/
def entryMaterialL : EntryMaterial T.ancL y (Stage.reindex (T.g (T.NY y)) Tg) where
  entry := T.occL _ (T.chosenMaterial y hT).entry
  sameStage := by
    change stage (T.regL _).source = _
    have hs : stage (T.reg _ (T.chosenMaterial y hT).entry) = some Tg :=
      (T.chosenMaterial y hT).sameStage
    rw [T.material_entry_source y hT,stage_reindex,hs]
    rfl
  first := by
    change IsEntry (T.regL _).source
    rw [T.material_entry_source y hT]
    exact (isEntry_reindex _ _).mpr (T.chosenMaterial y hT).first
  at_or_before := by
    rw [T.rank_occL,T.rank_snap y]
    by_cases he : (T.chosenMaterial y hT).entry = T.XY y
    · rw [he]
    · have hd : T.DNeed _ (T.chosenMaterial y hT).entry (T.XY y) :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Tg,hT,rfl,he⟩)))))
      have hedge : T.Edge (T.pos _ (T.chosenMaterial y hT).entry) (T.pos _ (T.XY y)) := by
        change T.Edge _ (T.pos _ (T.snapOcc (T.lsite y).2))
        rw [T.snapOcc_pos]
        exact T.edge_of_dneed (T.lsite y).2 hd
      exact (T.g_edge hedge).le
  recipe i := castNeed (get_cast_eq' (needs_reindex (T.g (T.NY y)) Tg) i)
    (Recipe.reindex (T.g (T.NY y))
      ((T.chosenMaterial y hT).recipe (Fin.cast (congrArg List.length
          (needs_reindex (T.g (T.NY y)) Tg)) i)))
  realized i := castRealized (get_cast_eq' (needs_reindex (T.g (T.NY y)) Tg) i)
    (T.realizedMaterialL y hT (Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) Tg)) i))

end Material

/-- The tower limit retains all chosen finite materials with their actual decorations. -/
def materialsL : AuthenticatedMaterials T.ancL where
  material y target htarget := by
    change stage (AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y))) = some target at htarget
    rw [stage_reindex] at htarget
    cases hs : stage (T.reg _ (T.XY y)) with
    | none => rw [hs] at htarget; cases htarget
    | some Tg =>
      rw [hs] at htarget
      exact castStage (Option.some.inj htarget) (T.entryMaterialL y hs)

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms aux_bound

open Tile.Construction.Tower.Sites in
#print axioms TowerData.writer_unbound_lvl

open Tile.Construction.Tower.Sites in
#print axioms TowerData.entryMaterialL

open Tile.Construction.Tower.Sites in
#print axioms TowerData.materialsL


